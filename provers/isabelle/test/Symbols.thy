theory Symbols
  imports Main
begin

text ‹Raw characters like ∀ and ε take more bytes in the file than chars as the prover reads them,
  and a symbol like \<forall> takes more chars than one.›

definition ε :: nat where "ε = 0"

(* unused: `using refl` and `append_Nil` *)
lemma raw: "∀x::nat. x + ε = x"
  using refl by (simp add: ε_def append_Nil)

(* unused: `using refl conjI` *)
lemma escaped: "\<forall>x::nat. x + ε = x"
  using refl conjI by (simp add: ε_def)

(* unused: both assumptions, reported but kept *)
lemma assumed:
  assumes "α = α" and "β = β"
  shows "ε = 0"
  by (simp add: ε_def)

(* faster_step: `simp only:` with the rules the step used, ε_def raw *)
lemma slow: "g (x + ε) ((2::nat)^200 * 3^150) = g x ((2::nat)^200 * 3^150)"
  by (simp add: ε_def)

end
