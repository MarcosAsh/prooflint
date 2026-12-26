theory Oracles
  imports Main
begin

text \<open>An edit must not make a proof depend on an oracle, here `eval`, that it did without.\<close>

definition val :: nat where "val = 7"

lemma val_def': "val = 7" by (simp only: val_def)
lemma val_eval [simp]: "val = 7" by eval

(* nothing: without the fact, simp proves it by val_eval *)
lemma o1: "val = 7"
  using val_def' by (assumption | simp)

(* nothing, and the same for a lemma without a name *)
lemma "val = 7"
  using val_def' by (assumption | simp)

(* the fact: auto uses val_eval with it too *)
lemma o2: "val = 7"
  using val_def' by auto

(* the fact *)
lemma o3: "(1::nat) = 1"
  using val_def' by simp

(* no faster step: simp is faster, but uses val_eval *)
lemma o4: "val = 7"
  by (sleep 1, rule val_def')

(* simp *)
lemma o5: "val = 7"
  by (sleep 1, simp)

context
  fixes n :: nat
  assumes n: "n = val"
begin

(* nothing *)
lemma o6: "n = 7"
  using n val_def' by (metis | simp)

end

end
