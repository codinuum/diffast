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

(* Project only onto nodes that survived conversion. The XML graph is
   already validated. Its IDs never become UIDs or cross-file keys. *)
module Binding = Diffast_misc.Binding
module Spec = Diffast_core.Spec
module Loc = Diffast_misc.Loc

type state = {
  mutable defs : bool;
  mutable scopes : bool;
}

let empty () = { defs=false; scopes=false }

type occurrence = {
  node : Spec.node_t;
  attrs : (string * string) list;
  enclosing : string option;
}

type definition = {
  target : Spec.node_t;
  bid : Binding.ID.t;
  name : string;
  local : bool;
  mutable count : Binding.use_count;
}

let single_name (node : Spec.node_t) =
  let lab = Label.getlab node in
  match List.filter (fun (k,_) -> Label.is_attr_for_named k) lab.Label.elem_attrs with
  | [("name", name)] when
      name <> "" &&
      not (String.exists (function ' ' | '\n' | '\t' | '\r' | ',' | ';' -> true | _ -> false) name)
    -> begin
      try
        if node#data#get_name = name then
          Some name
        else
          None
      with Not_found -> None
    end
  | _ -> None

let valid_position loc =
  loc.Loc.start_offset >= 0 && loc.Loc.start_offset <= loc.Loc.end_offset &&
  (loc.Loc.start_line < 0 || loc.Loc.start_line < loc.Loc.end_line ||
   (loc.Loc.start_line = loc.Loc.end_line && loc.Loc.start_char <= loc.Loc.end_char))

let project state tree entries =
  let live node =
    try tree#search_node_by_uid node#uid == node with Not_found -> false
  in
  let ids = new Binding.ID.generator in
  let defs = Hashtbl.create 64 and owners = Hashtbl.create 32 in
  let skipped_defs = ref 0 and skipped_refs = ref 0 and skipped_scopes = ref 0 in
  (* Entries include removed descendants of HugeArray. In particular a
     missing reference invalidates an otherwise complete usage count. *)
  List.iter
    (fun {node; attrs; _} ->
      let find k = List.assoc_opt k attrs in
      Option.iter
        (fun id ->
          if live node then
            Hashtbl.add owners id node
          else
            incr skipped_scopes
        ) (find "scope");
      Option.iter
        (fun id ->
          match find "local", single_name node with
          | Some local, Some name when live node && valid_position node#data#src_loc -> begin
              let count =
                if find "uses_complete" = Some "true" then
                  Binding.Used 0
                else
                  Binding.Unknown
              in
              Hashtbl.add defs id
                {target=node; bid=ids#gen; name; local=(local="true"); count}
          end
          | _ -> incr skipped_defs
        ) (find "def")
    ) entries;
  state.scopes <- Hashtbl.length owners > 0;
  state.defs <- Hashtbl.length defs > 0;
  List.iter
    (fun {node; attrs; enclosing} ->
      let find k = List.assoc_opt k attrs in
      if live node && List.exists (fun k -> List.mem_assoc k attrs) ["def";"ref";"ref_state"] then begin
        let scope = match find "in_scope" with Some _ as s -> s | None -> enclosing in
        Option.iter (fun key -> Option.iter node#data#set_scope_node
            (Hashtbl.find_opt owners key)) scope
      end;
      Option.iter
        (fun id ->
          match Hashtbl.find_opt defs id with
          | Some d when live node && Option.is_some (single_name node) -> begin
              let loc = d.target#data#src_loc in
              node#data#set_binding (Binding.Use (d.bid, Some (d.target#uid, loc)));
              match d.count with
              | Binding.Used n -> d.count <- Binding.Used (n+1)
              | Binding.Unknown -> ()
          end
          | Some d -> d.count <- Binding.Unknown; incr skipped_refs
          | None -> incr skipped_refs
        ) (find "ref")
    ) entries;
  Hashtbl.iter
    (fun _ d ->
      d.target#data#set_binding (Binding.make_def d.bid d.count d.local);
      tree#add_to_bid_tbl d.bid d.name;
      tree#add_to_def_bid_tbl d.bid d.target
    ) defs;
  !skipped_defs, !skipped_refs, !skipped_scopes

(* A standalone read keeps all usable metadata. Only a comparison needs
   the intersection, independently for bindings and scope annotations. *)
let prepare_pair (left : Spec.tree_t) (right : Spec.tree_t) =
  let a = left#imported_info and b = right#imported_info in
  let bindings =
    Option.fold ~none:false ~some:(fun x -> x.Spec.has_defs) a &&
    Option.fold ~none:false ~some:(fun x -> x.Spec.has_defs) b
  in
  let scopes =
    Option.fold ~none:false ~some:(fun x -> x.Spec.has_scopes) a &&
    Option.fold ~none:false ~some:(fun x -> x.Spec.has_scopes) b
  in
  let restrict info = info.Spec.restrict ~bindings ~scopes in
  Option.iter restrict a;
  Option.iter restrict b;
  bindings
