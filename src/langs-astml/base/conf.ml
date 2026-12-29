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
(* astml/conf.ml *)

[%%prepare_logger]

(*module Xlist = Diffast_misc.Xlist*)
module Xprint = Diffast_misc.Xprint
module XML = Diffast_misc.XML
module Astml = Diffast_core.Astml

(*module M = Markup*)

(*let sprintf = Printf.sprintf*)

let conf_ns = "http://codinuum.com/diffts/diffast/conf#"

let conf_prefix = "dc"

(*
let add_conf_prefix = Astml.add_prefix conf_prefix
*)
let add_conf_prefix ln = conf_ns ^ ln

let collapse_targets_tag         = add_conf_prefix "collapse_targets"
let category_tag                 = add_conf_prefix "category"
let attr_cond_tag                = add_conf_prefix "attr_cond"
let pair_tag                     = add_conf_prefix "pair"
let relabel_allowed_tag          = add_conf_prefix "relabel_allowed"
let relabel_disallowed_tag       = add_conf_prefix "relabel_disallowed"
let anonymize2_rules_tag         = add_conf_prefix "anonymize2_rules"
let anonymize3_rules_tag         = add_conf_prefix "anonymize3_rules"
let to_be_notified_tag           = add_conf_prefix "to_be_notified"
let forced_to_be_collapsible_tag = add_conf_prefix "forced_to_be_collapsible"
let boundary_nodes_tag           = add_conf_prefix "boundary_nodes"
let partition_nodes_tag          = add_conf_prefix "partition_nodes"
let sequence_nodes_tag           = add_conf_prefix "sequence_nodes"
let ntuple_nodes_tag             = add_conf_prefix "ntuple_nodes"

let statement_nodes_tag          = add_conf_prefix "statement_nodes"
let block_nodes_tag              = add_conf_prefix "block_nodes"
let op_nodes_tag                 = add_conf_prefix "op_nodes"
let assignment_nodes_tag         = add_conf_prefix "assignment_nodes"
let scope_creating_nodes_tag     = add_conf_prefix "scope_creating_nodes"
let parameter_nodes_tag          = add_conf_prefix "parameter_nodes"
let primary_nodes_tag            = add_conf_prefix "primary_nodes"

let cannot_be_keyroot_tag        = add_conf_prefix "cannot_be_keyroot"

let name_attr                    = "name"
let ast_ns_attr                  = "astns"


(* A local output prefix for a language outside the built-in registry.
   Keep the ASTML and tree metadata prefixes reserved. *)
let check_prefix ns p =
  let initial = function
    | 'A'..'Z' | 'a'..'z' | '_' -> true
    | _ -> false
  in
  let valid = function
    | '0'..'9' | '-' | '.' -> true
    | c -> initial c
  in
  if
    p = "" ||
    not (initial p.[0]) ||
    not (String.for_all valid p) ||
    String.starts_with ~prefix:"xml" (String.lowercase_ascii p) ||
    p = Astml.default_prefix ||
    p = Diffast_misc.Otree.cca_prefix ||
    List.exists (fun (q, uri) -> q = p && uri <> ns) Astml.parser_tbl
  then
    Xprint.failure "invalid or reserved ASTML prefix %S" p;
  p

(*let escape s = s

let attrs_to_string =
  Xlist.to_string (fun (n, v) -> n^"=\""^v^"\"") " "

let elem_pat_to_string (tag_pat, attrs) =
  sprintf "\"%s\"%s"
    tag_pat
    (if attrs = [] then "" else sprintf " (%s)" (attrs_to_string attrs))

let do_elem nd name f = if name = nd#tag then f nd*)

(* The right side of an anonymization rule is a Str replacement template,
   not a second regular expression. Keep it separate from symmetric pairs. *)
type category = Str.regexp * (string * string) list

let error path (nd:XML.node) fmt =
  Printf.ksprintf
    (fun msg ->
      let line, col = nd#lc in
      Xprint.failure "%s:%d:%d: <%s>: %s" path line (col + 1) nd#localname msg
    ) fmt

let elements path (nd:XML.node) =
  List.filter
    (fun (child:XML.node) ->
      if child#tag <> "" then
        true
      else if String.trim child#data = "" then
        false
      else
        error path nd "unexpected text"
    ) nd#children

let attributes (nd:XML.node) =
  List.filter_map
    (fun ((uri, local), value) ->
      if uri = "http://www.w3.org/2000/xmlns/" then
        None
      else
        Some (uri ^ local, value)
    ) nd#raw_attr_list

let check_attrs path nd allowed =
  List.iter
    (fun (key, _) ->
      if not (List.mem key allowed) then
        error path nd "unexpected attribute %S" key
    ) (attributes nd)

let category_name path (nd:XML.node) =
  if nd#tag <> category_tag then
    error path nd "expected dc:category";
  check_attrs path nd [name_attr];
  match List.assoc_opt name_attr nd#attr_list with
  | Some s when String.trim s <> "" -> s
  | _ -> error path nd "missing or empty category name"

let compile path heading nd pat =
  (* Preserve capture numbering and the legacy Str anchoring convention. *)
  try
    Str.regexp ("^"^pat^"$")
  with
  | Failure msg | Invalid_argument msg ->
      error path nd "%s: invalid regexp %S: %s" heading pat msg

let category path heading nd : category =
  let pat = category_name path nd in
  let attrs = List.concat_map
      (fun cond ->
        if cond#tag <> attr_cond_tag then
          error path cond "expected dc:attr_cond";
        if elements path cond <> [] then
          error path cond "attr_cond must be a leaf";
        let attrs = attributes cond in
        if attrs = [] then
          error path cond "empty attr_cond";
        attrs
      ) (elements path nd)
  in
  List.iter
    (fun (key, value) ->
      if List.assoc key attrs <> value then
        error path nd "%s: conflicting conditions for %S" heading key
    ) attrs;
  compile path heading nd pat, attrs

let check_template path nd pat template =
  (* Match an empty alternative to check the group numbers with Str itself.
     An existing but unmatched group raises Not_found. *)
  if String.contains template '\\' then begin
    ignore (Str.string_match (Str.regexp ("\\|" ^ pat)) "" 0);
    let rec scan i =
      if i < String.length template then
        if template.[i] <> '\\' then
          scan (i + 1)
        else if i + 1 = String.length template then
          error path nd "trailing backslash in replacement %S" template
        else begin
          (match template.[i+1] with
           | '0'..'9' as digit -> begin
               try
                 ignore (Str.group_beginning (Char.code digit - Char.code '0'))
               with
               | Not_found -> ()
               | Invalid_argument _ ->
                   error path nd "undefined group \\%c in replacement for %S" digit pat
           end
           | _ -> ());
          scan (i + 2)
        end
    in
    scan 0
  end

let pair path heading nd =
  if nd#tag <> pair_tag then
    error path nd "%s: expected dc:pair" heading;
  check_attrs path nd [];
  match elements path nd with
  | [a; b] -> a, b
  | _ -> error path nd "%s: expected exactly two categories" heading

let rewrite path heading nd =
  let a, b = pair path heading nd in
  let pat = category_name path a and template = category_name path b in
  let re = compile path heading a pat in
  if elements path a <> [] || elements path b <> [] then
    error path nd "%s: attribute conditions unsupported for anonymization" heading;
  check_template path b pat template;
  re, template


exception Not_parsed


[%%capture_path
class _c source = object (self)

  val cache_signature =
    match source with
    | `Namespace ns -> "builtin:" ^ ns
    | `File path -> Diffast_misc.Xhash.(digest_hex_of_file SHA256 path)

  method cache_signature = cache_signature

  val mutable doc = None
  method get_doc =
    match doc with
    | None -> raise Not_parsed
    | Some doc -> doc

  val mutable ast_ns = "unknown"
  method ast_ns = ast_ns

  val mutable prefix = "unknown"
  method prefix = prefix

  val mutable collapse_targets = []
  method collapse_targets = collapse_targets

  val mutable forced_to_be_collapsible = []
  method forced_to_be_collapsible = forced_to_be_collapsible

  val mutable relabel_allowed_table = []
  method relabel_allowed_table = relabel_allowed_table

  val mutable relabel_disallowed_table = []
  method relabel_disallowed_table = relabel_disallowed_table

  val mutable anonymize2_rules = []
  method anonymize2_rules = anonymize2_rules

  val mutable anonymize3_rules = []
  method anonymize3_rules = anonymize3_rules

  val mutable to_be_notified = []
  method to_be_notified = to_be_notified

  val mutable boundary_nodes = []
  method boundary_nodes = boundary_nodes

  val mutable partition_nodes = []
  method partition_nodes = partition_nodes

  val mutable sequence_nodes = []
  method sequence_nodes = sequence_nodes

  val mutable ntuple_nodes = []
  method ntuple_nodes = ntuple_nodes

  val mutable statement_nodes = []
  method statement_nodes = statement_nodes

  val mutable block_nodes = []
  method block_nodes = block_nodes

  val mutable op_nodes = []
  method op_nodes = op_nodes
 
  val mutable assignment_nodes = []
  method assignment_nodes = assignment_nodes

  val mutable scope_creating_nodes = []
  method scope_creating_nodes = scope_creating_nodes

  val mutable parameter_nodes = []
  method parameter_nodes = parameter_nodes

  val mutable primary_nodes = []
  method primary_nodes = primary_nodes

  val mutable cannot_be_keyroot = []
  method cannot_be_keyroot = cannot_be_keyroot


  method parse =
    match source with
    | `Namespace ns -> ast_ns <- ns; prefix <- Astml.get_prefix_by_ns ns
    | `File path -> self#parse_file path

  method private parse_file conf_file =
    [%debug_log "reading \"%s\"..." conf_file];

    try
      let root = XML.parse_file ~strict:true conf_file in
      doc <- Some root;

      ast_ns <- (
        try root#get_attr ast_ns_attr with
        | XML.Attr_not_found _ -> Xprint.failure "%s: missing astns" conf_file
       );
      if
        ast_ns = "" ||
        ast_ns = Astml.ast_ns ||
        ast_ns = Diffast_misc.Otree.cca_ns ||
        String.exists (fun c -> c <= ' ') ast_ns
      then
        Xprint.failure "%s: invalid or reserved astns %S" conf_file ast_ns;
      prefix <- (
        try check_prefix ast_ns (root#get_attr "prefix") with
        | XML.Attr_not_found _ ->
            try Astml.get_prefix_by_ns ast_ns with
            | Not_found ->
                Xprint.failure "%s: prefix required for astns %S" conf_file ast_ns
       );
      [%debug_log "ast namespace=%S prefix=%S" ast_ns prefix]

      (*begin
        try
          let a = root#get_attr ast_ns_attr in
          ast_ns <- a
        with
        | Not_found -> Xprint.failure "Astml.Conf.c#parse: \"%s\" attribute not found" ast_ns_attr
      end;
      [%debug_log "ast name space=\"%s\"" ast_ns];
      try
        prefix <- Astml.get_prefix_by_ns ast_ns;
        [%debug_log "prefix=\"%s\"" prefix]
      with
      | Not_found -> Xprint.failure "Astml.Conf.c#parse: prefix for \"%s\" not found" ast_ns*)
    with
    | Failure msg -> Xprint.error "%s" msg; exit 1
    | e -> Xprint.error "%s: %s" conf_file (Printexc.to_string e); exit 1

  method private load_rules path root =
    (* As before, the last rule in the document takes precedence. *)
    List.iter
      (fun section ->
        let heading = section#localname in
        check_attrs path section [];
        let nodes = elements path section in
        let prepend f acc = List.rev_append (List.map f nodes) acc in
        let cats = category path heading in
        let pairs nd =
          let a, b = pair path heading nd in
          cats a, cats b
        in
        match section#tag with
        | tag when tag = collapse_targets_tag ->
            collapse_targets <- prepend cats collapse_targets

        | tag when tag = forced_to_be_collapsible_tag ->
            forced_to_be_collapsible <- prepend cats forced_to_be_collapsible

        | tag when tag = to_be_notified_tag ->
            to_be_notified <- prepend cats to_be_notified

        | tag when tag = boundary_nodes_tag ->
            boundary_nodes <- prepend cats boundary_nodes

        | tag when tag = partition_nodes_tag ->
            partition_nodes <- prepend cats partition_nodes

        | tag when tag = sequence_nodes_tag ->
            sequence_nodes <- prepend cats sequence_nodes

        | tag when tag = ntuple_nodes_tag ->
            ntuple_nodes <- prepend cats ntuple_nodes

        | tag when tag = cannot_be_keyroot_tag ->
            cannot_be_keyroot <- prepend cats cannot_be_keyroot

        | tag when tag = statement_nodes_tag ->
            statement_nodes <- prepend cats statement_nodes

        | tag when tag = block_nodes_tag ->
            block_nodes <- prepend cats block_nodes

        | tag when tag = op_nodes_tag ->
            op_nodes <- prepend cats op_nodes

        | tag when tag = assignment_nodes_tag ->
            assignment_nodes <- prepend cats assignment_nodes

        | tag when tag = scope_creating_nodes_tag ->
            scope_creating_nodes <- prepend cats scope_creating_nodes

        | tag when tag = parameter_nodes_tag ->
            parameter_nodes <- prepend cats parameter_nodes

        | tag when tag = primary_nodes_tag ->
            primary_nodes <- prepend cats primary_nodes

        | tag when tag = relabel_allowed_tag ->
            relabel_allowed_table <- prepend pairs relabel_allowed_table

        | tag when tag = relabel_disallowed_tag ->
            relabel_disallowed_table <- prepend pairs relabel_disallowed_table

        | tag when tag = anonymize2_rules_tag ->
            anonymize2_rules <- prepend (rewrite path heading) anonymize2_rules

        | tag when tag = anonymize3_rules_tag ->
            anonymize3_rules <- prepend (rewrite path heading) anonymize3_rules

        | _ -> error path section "unknown ASTML rule section %S" section#tag

      ) (elements path root)

  (*method private get_attr_cond cat_nd =
    let list = cat_nd#children in
    let cond = ref [] in
    List.iter
      (fun nd ->
        do_elem nd attr_cond_tag
          (fun n ->
            cond := (n#attr_list) @ !cond
          )
      ) list;
    !cond

  method private get_pattern_list heading_tag =
    let doc = self#get_doc in

    let pat_list = ref [] in

    let proc_category nd =
      let cat = nd#get_attr name_attr in
      let attr_cond = self#get_attr_cond nd in
      pat_list := (cat, attr_cond)::!pat_list
    in

    let proc_heading nd =
      let targets = nd#children in
      List.iter
        (fun nd ->
          do_elem nd category_tag proc_category
        ) targets
    in
    begin
      try
        let list = doc#children in
        List.iter
          (fun nd ->
            do_elem nd heading_tag proc_heading
          ) list;

        begin %debug_block
          List.iter
            (fun elem_pat ->
              [%debug_log "(%s): %s" heading_tag
                (elem_pat_to_string elem_pat)]
            ) !pat_list;
        end

      with
      | e -> Xprint.error "(%s): %s" heading_tag (Printexc.to_string e); exit 1
    end;
    [%debug_log "(%s): done." heading_tag];
    !pat_list


  method set_collapse_targets =
    collapse_targets <- self#get_pattern_list collapse_targets_tag

  method set_forced_to_be_collapsible =
    forced_to_be_collapsible <- self#get_pattern_list forced_to_be_collapsible_tag

  method set_to_be_notified =
    to_be_notified <- self#get_pattern_list to_be_notified_tag

  method set_boundary_nodes =
    boundary_nodes <- self#get_pattern_list boundary_nodes_tag

  method set_partition_nodes =
    partition_nodes <- self#get_pattern_list partition_nodes_tag

  method set_sequence_nodes =
    sequence_nodes <- self#get_pattern_list sequence_nodes_tag

  method set_ntuple_nodes =
    ntuple_nodes <- self#get_pattern_list ntuple_nodes_tag


  method set_cannot_be_keyroot =
    cannot_be_keyroot <- self#get_pattern_list cannot_be_keyroot_tag


  method private get_pattern_pair_list heading_tag =
    let doc = self#get_doc in

    let pat_pair_list = ref [] in

    let proc_pair nd =
      let cats = nd#children in
      let l = ref [] in
      List.iter
        (fun nd ->
          do_elem nd category_tag
            (fun n ->
              let c = n#get_attr name_attr in
              let attr_cond = self#get_attr_cond n in
              l := (c, attr_cond)::!l
            )
        ) cats;
      match !l with
      | c1::c2::_ ->
          pat_pair_list := (c2, c1)::!pat_pair_list
      | _ -> [%warn_log "not a pair"]
    in

    let proc_heading nd =
      let pairs = nd#children in
      List.iter
        (fun nd ->
          do_elem nd pair_tag proc_pair
        ) pairs
    in
    begin
      try
        let list = doc#children in
        List.iter
          (fun nd ->
            do_elem nd heading_tag proc_heading
          ) list;

        begin %debug_block
          List.iter
            (fun (epat1, epat2) ->
              [%debug_log "(%s): %s -- %s" heading_tag
                (elem_pat_to_string epat1) (elem_pat_to_string epat2)]
            ) !pat_pair_list;
        end

      with
      | e -> Xprint.error "(%s): %s" heading_tag (Printexc.to_string e); exit 1
    end;
    [%debug_log "(%s): done." heading_tag];
    !pat_pair_list


  method set_relabel_allowed_table =
    relabel_allowed_table <- self#get_pattern_pair_list relabel_allowed_tag

  method set_relabel_disallowed_table =
    relabel_disallowed_table <- self#get_pattern_pair_list relabel_disallowed_tag

  method set_anonymize2_rules =
    anonymize2_rules <- self#get_pattern_pair_list anonymize2_rules_tag

  method set_anonymize3_rules =
    anonymize3_rules <- self#get_pattern_pair_list anonymize3_rules_tag*)

  initializer
    self#parse;
    match source with
    | `Namespace _ -> ()
    | `File path ->
        try
          self#load_rules path self#get_doc
        with
        | Failure msg -> Xprint.error "%s" msg; exit 1

        (*self#set_collapse_targets;
        self#set_forced_to_be_collapsible;
        self#set_relabel_allowed_table;
        self#set_relabel_disallowed_table;
        self#set_anonymize2_rules;
        self#set_anonymize3_rules;
        self#set_to_be_notified;
        self#set_boundary_nodes;
        self#set_partition_nodes;
        self#set_sequence_nodes;
        self#set_ntuple_nodes;
        self#set_cannot_be_keyroot;*)

end (* of class Conf._c *)
]

class c conf_file = _c (`File conf_file)
