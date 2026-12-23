(*  Title:      isabelle_linter/ml/linter_xlint.ML

Print functions for xlint's Isabelle server.
*)

structure Linter_Xlint =
struct

open Linter_Query;

(*linter_try_runs N RUN_MS M: `by M`, as repeat runs it; for xlint.*)
val _ =
  register "linter_try_runs" (fn _ => fn [n, run_ms, text] => fn st =>
    repeat n run_ms (run_by st text) (K (K I)));

(*linter_open_runs N RUN_MS KIND M G: linter_try_open, as repeat runs it.*)
val _ =
  register "linter_open_runs" (fn _ =>
    fn [n, run_ms, kind, text, goal] => fn st =>
      repeat n run_ms (Linter_Faster_Step.run_step kind st text)
        (fn limit => Linter_Faster_Step.check_goal limit goal o map_filter I));

(*linter_run_runs N RUN_MS TEXT ORIGINAL: linter_run, as repeat runs it.*)
val _ =
  register "linter_run_runs" (fn _ => fn [n, run_ms, text, original] => fn st =>
    repeat n run_ms (run_state st text) (fn limit => check_edit limit st original text o hd));

end;
