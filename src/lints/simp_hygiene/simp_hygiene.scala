/* How often a lemma's proof tried each simp rule, as ml/linter_rule_stats.ML counts it. It needs an
   Isabelle built with etc/simpstats.patch. */

package isabelle.isabelle_linter

import isabelle._


object Simp_Hygiene {
  /* The patched Isabelle sets this in its etc/settings. */
  def available: Boolean = Isabelle_System.getenv("ISABELLE_RULE_STATISTICS") == "true"

  sealed case class Rule(name: String, tried: Long, used: Long)

  /* None if the lemma did not finish. The other fields of a line are not reported. */
  def rules(answer: Pide.Answer): Option[List[Rule]] =
    for (lines <- answer.get("rules") if answer.get("proved").contains("1"))
      yield Library.split_lines(lines).filter(_.nonEmpty).map(Library.space_explode('\t', _)).collect({
        case List(name, tried, _, used, _, _) => Rule(name, tried.toLong, used.toLong) })
}
