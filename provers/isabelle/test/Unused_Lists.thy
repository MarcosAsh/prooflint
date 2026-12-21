theory Unused_Lists
  imports Main
begin

lemma empty_section: "rev (rev xs) = xs"
  using append_Nil by (auto simp add:)

lemma last_unfold: "True"
  unfolding append_Nil rev_append ..

lemma two_sections: "rev (rev xs) = xs"
  by (auto simp add: append_Nil elim!: conjE)

lemma only_section: "([]::nat list) @ xs = xs"
  by (auto simp only: append_Nil)

lemma partial: "rev (rev xs) = xs"
  by (simp only: rev_rev_ident append_Nil)

lemma modifier: "rev (rev xs) = xs"
  by (auto simp: rev_append simp del: append_Nil)

lemma quoted: "''by (simp)'' = ''by (simp)''"
  using rev_append by simp

lemma after_separator: "rev (rev xs) = xs"
  by (rule sym; simp add: append_Nil)

end
