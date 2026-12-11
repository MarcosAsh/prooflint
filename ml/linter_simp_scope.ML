(*  Title:      isabelle_linter/ml/linter_simp_scope.ML

Print functions for simp_scope.
*)

structure Linter_Simp_Scope =
struct

open Linter_Query;

(* theorems of a fact, for simp_scope *)

fun eval_fact ctxt text =
  let
    val keywords = Thy_Header.get_keywords (Proof_Context.theory_of ctxt);
    val toks = Token.explode keywords Position.none text |> filter Token.is_proper;
  in
    (case Scan.read Token.stopper Parse.thms1 toks of
      SOME srcs => Attrib.eval_thms ctxt srcs
    | NONE => error ("Cannot parse fact " ^ quote text))
  end;

(*The name (name, i) as written here, if it denotes thm.*)
fun denotes ctxt thm (name, i) =
  (case extern_fact ctxt name of
    SOME xname =>
      let
        val ths = Proof_Context.get_fact ctxt (Facts.named xname) handle ERROR _ => [];
        val k = if i = 0 then 1 else i;
      in
        if (i > 0 orelse length ths = 1) andalso k <= length ths andalso Thm.eq_thm_prop (nth ths (k - 1), thm)
        then SOME (xname ^ Thm_Name.print_suffix (name, i)) else NONE
      end
  | NONE => NONE);

(*`lemmas defs = a_def b_def` renames its theorems: defs(2), a_def.*)
fun names_below thy thm =
  let
    fun down 0 _ = []
      | down n th =
          (case try (Thm_Deps.thm_deps thy) [th] of
            SOME [(_, name)] =>
              (case try (Global_Theory.get_thm_name thy) (name, Position.none) of
                SOME th' => if Thm.eq_thm_prop (th, th') then name :: down (n - 1) th' else []
              | NONE => [])
          | _ => []);
  in down 5 thm end;

(*Global identity and most specific name; a note only gives a hint like local.simps(1).*)
fun global_name ctxt thm =
  let val thy = Proof_Context.theory_of ctxt in
    (case Global_Theory.lookup_thm thy thm of
      SOME (id, (name, _)) =>
        (case get_first (denotes ctxt thm) (rev (names_below thy thm) @ [name, Thm.get_name_hint thm]) of
          SOME xname => SOME (id, xname)
        | NONE => NONE)
    | NONE => NONE)
  end;

fun print_names [] = "-"
  | print_names names = space_implode " " (distinct (op =) names);

(*The names of the fact's theorems that the proof used, and of all of them; "*" if one has no
  global name.*)
fun used_of ctxt deps text =
  let
    val members = map (global_name ctxt) (eval_fact ctxt text);
    val named = map_filter I members;
    val used = filter (fn (id, _) => member (op =) deps id) named;
  in
    if exists is_none members then ("*", "*")
    else (print_names (map #2 used), print_names (map #2 named))
  end;

fun used_members st text facts () =
  let
    val state = Toplevel.proof_of st;
    val ctxt = Proof.context_of state;
    val thy = Proof_Context.theory_of ctxt;
    val goal = finish_by (parse_methods thy text) state;
    val _ = Thm.no_prems goal orelse error "Unfinished proof";
    val deps = map #1 (Thm_Deps.thm_deps thy [Thm.close_derivation Position.none goal]);
  in map (used_of ctxt deps) facts end;

fun without_simps facts st =
  Toplevel.proof_of st |> Proof.map_context (fn ctxt =>
    ctxt
    |> Context_Position.set_visible false
    |> Simplifier.del_simps (maps (eval_fact ctxt) facts)
    |> Context_Position.restore_visible ctxt);



(** print functions **)

(*linter_used_members M F...: `by M`; usedI and allI are the theorems of fact FI that its proof
  used, and all of them, as used_of gives them.*)
val _ =
  register "linter_used_members" (fn limit => fn text :: facts => fn st =>
    let
      val (res, t) = timed limit (used_members st text facts);
      fun used us =
        maps (fn (i, (u, a)) => [("used" ^ string_of_int i, u), ("all" ^ string_of_int i, a)]) (map_index I us);
    in (verdict res, times t @ (case res of Exn.Res us => used us | Exn.Exn _ => [])) end);

(*linter_try_del M F...: `by M` with the theorems of the facts F deleted from the simpset.*)
val _ =
  register "linter_try_del" (fn limit => fn text :: facts => fn st =>
    let val (res, t) = timed limit (run_on (without_simps facts st) text)
    in (verdict res, times t @ failure res) end);

end;
