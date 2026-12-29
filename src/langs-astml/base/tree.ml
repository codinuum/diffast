(*
   Copyright 2012-2026 Codinuum Software Lab <https://codinuum.com>

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
*)
(* astml/tree.ml *)

[%%prepare_logger]

module Xhash = Diffast_misc.Xhash
module Sourcecode = Diffast_core.Sourcecode
module Triple = Diffast_core.Triple

open Common
open Label

module Tree = Sourcecode.Tree (Label)
open Tree


(*let comment_tag = "Comment"
let ignored_tag = "Ignored"*)

module Binding = Diffast_misc.Binding

module B = Astml_bindings
module P = Projection

class syntax_tree options root whole format_version keep = object
  inherit c options root whole as super
  method! private get_attrs =
    match format_version with
    | B.Legacy -> super#get_attrs
    | B.V1 -> super#get_attrs ^ " " ^ Astml.add_default_prefix "version" ^ "='1'"

  method! dump_astml ?comp path =
    if whole then
      super#dump_astml ?comp path
    else
      let saved = !keep in
      Fun.protect ~finally:(fun () -> keep := saved)
        (fun () -> keep := false; super#dump_astml ?comp path)
end

class document options root format_version state keep = object (self)
  inherit syntax_tree options root true format_version keep as super
  method! imported_info =
    if not (state.P.defs || state.P.scopes) then
      None
    else
      let restrict ~bindings ~scopes =
        if state.P.defs && not bindings then begin
          state.P.defs <- false;
          self#scan_whole_initial (fun n -> n#data#set_binding Binding.NoBinding);
          Hashtbl.clear bid_tbl;
          Hashtbl.clear def_bid_tbl
        end;
        if not scopes then state.P.scopes <- false
      in
      Some { Spec.has_defs=state.P.defs; has_scopes=state.P.scopes; restrict }

  (* Views reuse nodes, while copies receive fresh syntax-only nodes. Both
     retain the document version, never a partial set of serialized edges. *)
  method! private create root whole =
    if format_version = B.Legacy then
      super#create root whole
    else
      let t = new syntax_tree options root whole format_version keep in
      t#setup_initial_children;
      t#set_parser_name self#parser_name;
      t#set_source_path self#source_path;
      t#set_source_digest self#source_digest;
      (t :> c)
 end

[%%capture_path
let conv_loc ?(strict=false) loc =
  let read fmt f =
    if strict then
      Scanf.sscanf loc (fmt ^^ "%!") f
    else
      Scanf.sscanf loc fmt f
  in
  try
    read "%d:%d(%d)-%d:%d(%d)"
      (fun sl sc so el ec eo ->
        Loc.make so eo sl sc el ec
      )
  with _ -> try
    read "%d(%d)-%d(%d)"
      (fun sl so el eo ->
        Loc.make so eo sl (-1) el (-1)
      )
  with _ -> try
    read "%d-%d"
      (fun so eo ->
        Loc.make so eo (-1) (-1) (-1) (-1)
      )
  with _ -> try
    read "%dL,%dC-%dC(%d-%d)"
      (fun sl sc ec so eo -> Loc.make so eo sl sc sl ec)

  with _ -> try
    read "%dL(%d-%d)"
      (fun sl so eo -> Loc.make so eo sl (-1) sl (-1))
  with _ -> try
    read "%dL,%dC-%dL,%dC(%d-%d)"
      (fun sl sc el ec so eo -> Loc.make so eo sl sc el ec)

  with _ -> try
    read "%dL-%dL(%d-%d)"
      (fun sl el so eo -> Loc.make so eo sl (-1) el (-1))

  with
  | _ ->
      [%debug_log "illegal location format: %s" loc];
      Loc.dummy
]



(* Sourcecode.Tree compares _label by structural equality. Pass only the
   ordinary label to its constructor, even for labels with identical names
   but different arities. Delta serialization also uses the ordinary view. *)
class annotated_data options original view keep wire state = object (self)
  inherit node_data options ~annot:(if view == original then None else Some view) original as super

  method! has_explicit_scopes = state.P.scopes

  method! is_scope_creating =
    if state.P.scopes then
      List.mem_assoc (Astml.add_default_prefix "scope") wire
    else
      super#is_scope_creating

  method! scope_node = if state.P.scopes then super#scope_node else raise Not_found

  method! get_ident_use =
    if lab == original && Binding.is_use self#binding then self#get_name else ""

  method! _annotation =
    if lab == original then
      super#_annotation
    else
      Obj.repr null_annotation

  method! get_nargs = get_nargs (if lab == original then view else lab)

  method! get_nparams = get_nparams (if lab == original then view else lab)

  method! is_string_literal = is_string_literal (if lab == original then view else lab)

  method! is_int_literal = is_int_literal (if lab == original then view else lab)

  method! is_real_literal = is_real_literal (if lab == original then view else lab)

  method! is_literal = self#is_string_literal || self#is_int_literal || self#is_real_literal

  method! to_elem_data =
    if lab != original then
      super#to_elem_data
    else
      let name, attrs, body = to_elem_data self#src_loc view in
      name, (if !keep then wire @ attrs else attrs), body

end

let make_node options lab children hints keep bindings state =
  match hints, bindings with
  | [], [] when not state.P.scopes -> mknode options lab children
  | _ ->
      let view = if hints = [] then lab else with_hints lab hints in
      let data = new annotated_data options lab view keep bindings state in
      Otree.create_node2 options#uid_generator (data :> node_data) (Array.of_list children)

let conv_attrs ast_ns attrs =
  List.filter_map
    (fun ((uri, local), value) ->
      if uri = "http://www.w3.org/2000/xmlns/" then
        None
      else
        let name = uri^local in
        if List.mem name non_label_attrs_ then
          None
        else (* label tokens use local names within the selected language. *)
          Some ((if uri = ast_ns then local else name), value))
    attrs

(*let conv_attrs attrs =
  List.map
    (fun (n, v) -> (n, v))
    (List.filter (* filter out non-label attributes *)
       (fun (n, _) -> not (is_non_label_attr n))
       attrs
    )*)

exception Ignore


(* toplevel conversion function *)
[%%capture_path
let of_file (options : #Parser_options.c) parser_name file doc =

  let version = B.version file#path doc in
  let state = P.empty () and entries = ref [] in
  let project = version = B.V1 && options#use_binding_info_flag in
  B.validate ~on_scope:(fun () -> state.P.scopes <- project) file#path version doc;
  let keep_bindings = ref true in
  let ignored_regions = ref [] in

  let ast_ns = (get_conf parser_name)#ast_ns in

  (* XML attribute order has no meaning. Preserve legacy tokenized labels. *)
  let generic = not (Hashtbl.mem token_tbl ast_ns) in
  let label_attrs attrs =
    let labels = conv_attrs ast_ns attrs in
    if not generic then
      labels
    else begin
      List.iter
        (fun ((uri, local), _) ->
          if
            uri <> "" &&
            uri <> ast_ns &&
            uri <> "http://www.w3.org/2000/xmlns/" &&
            not (List.mem (uri^local) non_label_attrs_)
          then
            Xprint.failure "unexpected ASTML attribute namespace %S for %S" uri local
        ) attrs;
      let sorted = List.sort compare labels in
      let rec check = function
        | (k, _) :: ((k', _) :: _ as rest) ->
            if k = k' then Xprint.failure "ambiguous ASTML attribute %S" k;
            check rest
        | _ -> ()
      in
      check sorted;
      sorted
    end
  in

  [%debug_log "file=\"%s\" astns=\"%s\"" file#path ast_ns];

  let rec scan_xnode ?(ast_ns="") ?(enclosing=None) xnode =
    if
      generic &&
      xnode#tag <> xnode#localname &&
      xnode#tag <> ast_ns^xnode#localname
    then
      Xprint.failure "unexpected ASTML element %S for namespace %S" xnode#tag ast_ns;

    if B.ignored xnode#localname then begin
      let v = xnode#get_attr location_attr_name_ in
      let l = conv_loc v in
      ignored_regions := (l.Loc.start_offset, l.Loc.end_offset) :: !ignored_regions;
      raise Ignore
    end;

    (*let children = scan_xnodes ~ast_ns (B.children version xnode) in*)
    let bindings, attrs = List.partition B.is_binding xnode#raw_attr_list in
    let fields = List.map (fun ((_, k),v) -> k,v) bindings in
    let nested =
      match List.assoc_opt "scope" fields with
      | Some _ as s -> s
      | None -> enclosing
    in
    let children = scan_xnodes ~ast_ns ~enclosing:nested (B.children version xnode) in
(*
  [%debug_log "elem=%s attrs=[%s]"
  name
  (Xlist.to_string
  (fun (n, v) -> sprintf "%s='%s'" n v)"; " xnode#attr_list)];
 *)
    let bindings, attrs = List.partition B.is_binding xnode#raw_attr_list in
    let hints, attrs =
      List.partition
        (fun ((uri, local), _) -> uri = Astml.ast_ns && is_hint local)
        attrs
    in
    let hints = List.map (fun ((_, k), v) -> Astml.add_default_prefix k, v) hints in
    let nd =
      make_node options
        { elem_name   = xnode#localname;
          elem_attrs  = label_attrs attrs;
          elem_parser = parser_name;
          elem_ast_ns = ast_ns;
        }
        children hints keep_bindings (B.wire_attrs bindings) state
    in
    (* scan_xnodes folds right and builds children first. Prepending here
       restores document order, including entries later lost to HugeArray. *)
    if project && fields <> [] then
      entries := {P.node=nd; attrs=fields; enclosing} :: !entries;

    let attr = xnode#get_attr in

    let is_initializer_list =
      try
        let v = attr is_initializer_list_attr_name_ in
        v = "true"
      with
        XML.Attr_not_found _ -> false
    in
    let nd =
      if
        is_initializer_list &&
        options#ignore_huge_arrays_flag &&
        (List.length children) >= options#huge_array_threshold
      then
        let hash = (new c options nd false)#digest in
        (* Edges can cross the removed subtree in either direction. *)
        let _ = keep_bindings := false in
        make_node options
          { elem_name   = "HugeArray";
            elem_attrs  = ("hash",Xhash.to_hex hash)::(label_attrs attrs);
            elem_parser = parser_name;
            elem_ast_ns = ast_ns;
          } [] [] keep_bindings [] state
      else
        nd
    in
    begin
      try
        let v = attr location_attr_name_ in
        let strict = version = B.V1 && List.mem_assoc "def" fields in
        let l = conv_loc ~strict v in
        nd#data#set_loc l
      with
        XML.Attr_not_found _ -> ()
    end;
    begin
      try
        let v = attr frommacro_attr_name_ in
        nd#data#set_frommacro v
      with
        XML.Attr_not_found _ -> ()
    end;
    begin
      try
        let v = attr gid_attr_name_ in
        (*let gid = int_of_string v in*)
        (* Otree emits "#123G". Also accept legacy decimal IDs. *)
        let gid =
          if String.starts_with ~prefix:"#" v then
            Scanf.sscanf v "#%dG%!" Fun.id
          else
            int_of_string v
        in
        nd#data#set_gid gid
      with
        XML.Attr_not_found _ -> ()
    end;
    nd


  and scan_xnodes ~ast_ns ~enclosing nodes =
    List.fold_right
      (fun n l -> try (scan_xnode ~ast_ns ~enclosing n)::l with Ignore -> l) nodes []
  in

  let root = doc in

  let nd =
    match B.children version root with
    | [xnode] -> scan_xnode ~ast_ns xnode
    | _ -> Xprint.failure "\"%s\": invalid ASTML" file#path
  in

  [%debug_log "got nodes"];

  let tree = new document options nd version state keep_bindings in

  tree#set_ignored_regions !ignored_regions;

  begin
    try
      let p = root#get_attr parser_attr_name_ in
      tree#set_parser_name p;
      [%debug_log "parser_name <- %s" p]
    with
      XML.Attr_not_found _ -> warning_msg "parser name not found in \"%s\"" file#path
  end;
  begin
    try
      let s = root#get_attr source_attr_name_ in
      tree#set_source_path s;
      [%debug_log "source_path <- %s" s]
    with
      XML.Attr_not_found _ -> warning_msg "source name not found in \"%s\"" file#path
  end;
  begin
    try
      let d = root#get_attr source_digest_attr_name_ in
      tree#set_source_digest (Xhash.of_hex (decode_digest d));
      [%debug_log "source_digest <- %s" d]
    with
      XML.Attr_not_found _ -> warning_msg "source digest not found in \"%s\"" file#path
  end;

  [%debug_log "tree built"];

  tree#collapse;

  if project && !entries <> [] then begin
    let d, u, s = P.project state tree !entries in
    if d + u + s <> 0 then
      Xprint.verbose options#verbose_flag
        "ASTML %s: skipped %d definitions, %d references, %d scopes" file#path d u s
  end;

  [%debug_log "tree collapsed"];

  tree
]
