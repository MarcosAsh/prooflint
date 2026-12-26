theory Open_Steps
  imports Main
begin

lemma closes_one_goal: "x = (x::nat) \<and> rev (rev xs) = xs"
  apply (rule conjI)
   apply(sleep 1.5, simp)
  apply simp
  done

text \<open>Every candidate that works here also closes the goal, so the next step would fail.\<close>
lemma leaves_two_goals: "x = (x::nat) \<and> rev (rev xs) = xs"
  apply (sleep 1.5, rule conjI)
   apply (rule refl)
  apply (rule rev_rev_ident)
  done

text \<open>The rest of the proof also works once the goal is closed, so only the digest rejects that.\<close>
lemma leaves_goals_that_may_close: "x = (x::nat) \<and> rev (rev xs) = xs"
  apply (sleep 1.5, rule conjI)
  apply (simp_all)?
  done

lemma leaves_a_changed_goal:
  assumes "P (xs @ ys)"
  shows "P (([] @ xs) @ ys)"
  apply (sleep 1.5, simp only: append_Nil)
  apply (rule assms)
  done

lemma ends_with_a_method: "x = (x::nat) \<and> rev (rev xs) = xs"
proof (rule conjI)
  show "x = x" ..
qed (sleep 1.5, simp)

lemma ends_inside_a_proof: "rev (rev xs) = xs \<and> True"
proof -
  have "rev (rev xs) = xs \<and> x = (x::nat)"
  proof (rule conjI)
    show "x = x" ..
  qed (sleep 1.5, simp)
  then show ?thesis by simp
qed

lemma tagged:
  assumes "P (xs @ ys)"
  shows "P (([] @ xs) @ ys)"
  apply %invisible (sleep 1.5, simp only: append_Nil)
  apply (rule assms)
  done

text \<open>Without its fact the first method is a plain `simp`, which needs a space.\<close>
lemma two_methods:
  assumes "P (xs @ ys)"
  shows "P (([] @ xs) @ ys)"
  by(simp only: append_Nil) (rule assms)

lemma touches_the_end: "x = (x::nat) \<and> rev (rev xs) = xs"
proof (rule conjI)
  show "x = x" ..
qed (sleep 1.5, simp)end
