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

(* ASTML document versions and the optional v1 binding vocabulary. *)

module Astml = Diffast_core.Astml
module XML = Diffast_misc.XML

type version = Legacy | V1

let names = [
  "def"; "ref"; "ref_state"; "scope"; "in_scope";
  "local"; "uses_complete"; "space"; "access"
]

let is_binding ((uri, key), _) = uri = Astml.ast_ns && List.mem key names

let wire_attrs attrs =
  List.map (fun ((_, k), v) -> Astml.add_default_prefix k, v) attrs

exception Invalid of string

let invalid fmt = Printf.ksprintf (fun msg -> raise (Invalid msg)) fmt

let error path n kind key value detail =
  invalid "%S: ASTML node %d: %s a:%s=%S (%s)"
    path n kind key value detail

let fields path n (node : XML.node) =
  List.filter_map
    (function
      | ((uri, k), v) when uri = Astml.ast_ns -> begin
          if k = "binding_version" then
            error path n "obsolete-attribute" k v "use a:version on astml"

          else if k = "version" && n <> 0 then
            error path n "placement" k v "only allowed on astml"

          else if k = "version" || List.mem k names then
            Some (k, v)

          else
            None
      end
      | _ -> None
    ) node#raw_attr_list

let version path root =
  if root#localname <> Astml.astml_tag then
    invalid "%S: expected astml document element" path;
  let attrs = fields path 0 root in
  List.iter
    (fun (k,v) ->
      if k <> "version" then error path 0 "placement" k v "not allowed on astml"
    ) attrs;
  match List.assoc_opt "version" attrs with
  | None -> Legacy
  | Some "1" when root#tag = Astml.astml_tag -> V1
  | Some "1" -> invalid "%S: expected unqualified astml document element" path
  | Some v -> error path 0 "version" "version" v "expected 1"

let letter = function 'a'..'z' | 'A'..'Z' -> true | _ -> false

let token s =
  String.length s > 0 && String.length s <= 64 && letter s.[0] &&
  String.for_all (function '0'..'9' | '.' | '-' | '_' -> true | c -> letter c) s

let ignored = function "Comment" | "Ignored" -> true | _ -> false

(* Markup also provides text nodes for indentation. Count only syntax
   elements in v1, keeping legacy XML traversal unchanged. *)
let children ver (node : XML.node) =
  match ver with
  | Legacy -> node#children
  | V1 ->
      List.filter
        (fun (n : XML.node) -> n#localname <> "" || String.trim n#data <> "")
        node#children

(* Validate the input in document order, before dropping ignored regions or
   replacing large arrays. Scope owners become active only for descendants.
   Resolve forward references once all definition IDs have been seen. *)
let validate ?(on_scope=fun () -> ()) path ver (root : XML.node) =
  let defs = Hashtbl.create 64 and scopes = Hashtbl.create 32 in
  let active = Hashtbl.create 16 and refs = ref [] and count = ref 0 in
  let declare tbl n k v =
    match Hashtbl.find_opt tbl v with
    | None -> Hashtbl.add tbl v n
    | Some first ->
        error path n ("duplicate-"^k) k v (Printf.sprintf "first at node %d" first)
  in
  let check n hidden attrs =
    let has k = List.mem_assoc k attrs in
    let roles = List.filter (fun (k,_) -> List.mem k ["def";"ref";"ref_state"]) attrs in
    let reference = has "ref" || has "ref_state" in
    List.iter
      (fun (k, v) ->
        let fail kind = error path n kind k v in
        if ver = Legacy then
          fail "missing-version" "requires a:version=1";
        if hidden then
          fail "placement" "ignored subtree";

        match k with
        | "local" | "uses_complete" | "space" when not (has "def") ->
            fail "placement" "requires a:def"

        | "access" when not reference -> fail "placement" "requires a:ref or a:ref_state"

        | "in_scope" when roles = [] -> fail "placement" "requires a role"

        | "def" | "ref" | "ref_state" when List.length roles > 1 ->
            fail "role-conflict" "a:def, a:ref and a:ref_state are mutually exclusive"

        | "local" | "uses_complete" ->
            if v <> "true" && v <> "false" then
              fail "boolean" "expected true or false"

        | "ref_state" ->
            if not (List.mem v ["unresolved";"external";"ambiguous";"unsupported"]) then
              fail "ref-state" "unknown reference state"

        | "access" ->
            if not (List.mem v ["read";"write";"readwrite"]) then
              fail "access" "unknown access"

        | _ -> begin
            if not (token v) then
              fail "token" "expected [A-Za-z][A-Za-z0-9._-]{0,63}";
            match k with
            | "def" -> declare defs n k v
            | "ref" -> refs := (n, v)::!refs
            | "scope" -> declare scopes n k v; on_scope()
            | "in_scope" when not (Hashtbl.mem active v) ->
                fail "not-ancestor" "expected a scope on a strict ancestor"
            | _ -> ()
        end
      ) attrs
  in
  let rec visit hidden (node : XML.node) =
    incr count;
    let attrs = fields path !count node in
    let hidden = hidden || ignored node#localname in
    if attrs <> [] then check !count hidden attrs;
    let scope = List.assoc_opt "scope" attrs in
    Option.iter (fun s -> Hashtbl.add active s ()) scope;
    List.iter (visit hidden) (children ver node);
    Option.iter (Hashtbl.remove active) scope
  in
  let roots = children ver root in
  List.iter (visit false) roots;
  if List.length roots <> 1 then
    invalid "%S: expected one syntax tree under astml" path;
  List.iter
    (fun (n,v) ->
      if not (Hashtbl.mem defs v) then
        error path n "dangling" "ref" v "no matching a:def"
    ) (List.rev !refs)
