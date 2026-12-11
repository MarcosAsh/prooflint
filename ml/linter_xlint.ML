(*  Title:      isabelle_linter/ml/linter_xlint.ML

Print functions for xlint's Isabelle server.
*)

structure Linter_Xlint =
struct

open Linter_Query;

(*linter_try_runs N RUN_MS M: `by M`, as repeat runs it; for xlint.*)
val _ =
  register "linter_try_runs" (fn _ => fn [n, run_ms, text] => fn st => repeat n run_ms (run_by st text));

(*linter_run_runs N RUN_MS TEXT: the lemma text from the state before it, as repeat runs it.*)
val _ =
  register "linter_run_runs" (fn _ => fn [n, run_ms, text] => fn st => repeat n run_ms (run_text st text));

end;
