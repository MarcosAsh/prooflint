/* The methods that faster_step tries in place of a step: standard ones, some with the step's own
   facts, one per subgoal, and `simp only:` with the rules it used. */

package isabelle.isabelle_linter

import isabelle._


object Faster_Step {
  val methods: List[String] =
    List("simp", "auto", "blast", "fast", "fastforce", "force", "metis", "meson", "linarith", "presburger",
      "argo", "algebra")

  /* After `induction` or `cases`, these must close every subgoal left by the first method. */
  val closers: List[String] = List("simp_all", "auto", "(fastforce+)", "(force+)", "(blast+)")

  /* The standard methods, some with the step's own facts, and the step without each fact. */
  def candidates(step: Step): List[String] = {
    val swaps =
      step.split match {
        case Some((first, _)) => closing(step).map(first + " " + _)
        case None if step.kind == "qed" => closing(step) ::: whole(step)
        case None if step.kind == "apply" => clarifying(step) ::: whole(step)
        case None => whole(step)
      }
    (swaps ::: dropping(step)).filterNot(_ == step.methods).distinct
  }

  /* `apply` often only simplifies the goal. */
  def clarifying(step: Step): List[String] =
    "clarsimp" :: (if (step.facts.isEmpty) Nil else List("(clarsimp simp: " + step.facts.mkString(" ") + ")"))

  /* Methods for all the subgoals that `induction`, `cases` or a structured proof leaves. */
  def closing(step: Step): List[String] = {
    val facts = step.facts.mkString(" ")
    val with_facts =
      if (facts.isEmpty) Nil
      else List("(simp_all add: " + facts + ")", "(auto simp: " + facts + ")",
        "((fastforce simp: " + facts + ")+)", "((force simp: " + facts + ")+)")

    with_facts ::: closers
  }

  def whole(step: Step): List[String] = fact_methods(step) ::: methods

  def fact_methods(step: Step): List[String] = {
    val facts = step.facts.mkString(" ")
    if (facts.isEmpty) Nil
    else
      List("metis " + facts, "simp add: " + facts, "auto simp: " + facts, "fastforce simp: " + facts,
        "force simp: " + facts, "blast intro: " + facts).map("(" + _ + ")")
  }

  /* The step's own methods without one of their facts. */
  def dropping(step: Step): List[String] = {
    val start = step.range.start

    def cut(fact: List[Tok]): String = {
      val before = step.methods.substring(0, fact.head.range.start - start).nn.stripTrailing.nn
      val after = step.methods.substring(fact.last.range.stop - start).nn.stripLeading.nn
      val joined = if (after.startsWith(")")) before + after else before + " " + after
      Syntax.tidy("by " + joined).stripPrefix("by ")
    }

    Syntax.method_facts(step.cmd.body).map(cut)
  }


  /* `by M1 M2` to `by M1 (C1, C2, ...)`, with the fastest closer for each subgoal of M1 */

  def subgoal_closers(step: Step): List[String] = fact_methods(step) ::: methods

  /* The answer gives the number n of subgoals and for each subgoal i the index sub_i of its closer. */
  def per_subgoal(step: Step, first: String, answer: Pide.Answer): Option[String] = {
    val closers = subgoal_closers(step)
    val n = answer.long("n").getOrElse(0L).toInt
    val chosen = (1 to n).toList.map(i => answer.long("sub" + i).map(index => closers(index.toInt)))

    if (n < 2 || chosen.exists(_.isEmpty)) None
    else {
      val texts = chosen.flatten
      Some(first + " (" + (texts.init.map(one_goal) :+ texts.last).mkString(", ") + ")")
    }
  }

  /* auto works on every subgoal, and [1] keeps it to the first; it needs parentheses, as `auto[1]`
     is auto with an argument. */
  def one_goal(method: String): String =
    if (method == "auto") "(auto)[1]"
    else if (method.startsWith("(auto ")) method + "[1]"
    else method


  /* `simp only:` with the rules the step's own proof used, after any `induction` or `cases` */

  val simp_methods: Set[String] = Set("simp", "simp_all", "auto", "fastforce", "force", "clarsimp")

  def uses_simp(step: Step): Boolean = step.cmd.body.exists(t => simp_methods(t.source))

  def simp_only(step: Step, answer: Pide.Answer): Option[String] =
    answer.get("rules").filter(rules => answer.closes && rules.nonEmpty).map(Symbol.encode).map { rules =>
      step.split match {
        case Some((first, _)) => first + " (simp_all only: " + rules + ")"
        case None if answer.long("subgoals").exists(_ > 1) => "(simp_all only: " + rules + ")"
        case None => "(simp only: " + rules + ")"
      }
    }
}
