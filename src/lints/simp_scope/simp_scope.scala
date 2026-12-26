/* The simp rules that a `note` sets for a whole block, or that a `by` step adds to its simp methods,
   and the same text with only the rules the step needs. */

package isabelle.isabelle_linter

import isabelle._


object Simp_Scope {
  /* A note that loses its [simp], or a step whose methods name the rules of the notes it needs. */
  sealed abstract class Call { def range: Text.Range }
  sealed case class Note(note: Simp_Note) extends Call { def range: Text.Range = note.cmd.range }
  sealed case class Use(step: Step, methods: List[Simp_Method], notes: List[Simp_Note]) extends Call {
    def range: Text.Range = step.range
    def own: List[List[Tok]] = methods.flatMap(_.sections).flatMap(_.facts)
  }

  /* A fact or one of its theorems. With own, it replaces the use's own fact at that offset;
     otherwise it is added to the use's methods. */
  sealed case class Rule(name: String, fact: String, own: Option[Int] = None)

  /* With more rules than this, none is dropped. */
  private val max_tries = 12

  type Result = Either[List[Pide.Question], String]


  def calls(lemma: Lemma): List[Call] = {
    val notes =
      for {
        (cmd, i) <- lemma.cmds.zipWithIndex
        note <- Simp_Text.note(lemma.text, cmd)
      } yield (note, Simp_Text.scope(lemma.cmds, i))
    val uses =
      for {
        step <- lemma.steps
        in_scope = notes.collect({ case (note, scope) if scope.contains(step.cmd) => note })
        use = Use(step, Simp_Text.methods(step.cmd.body), in_scope)
        if use.methods.nonEmpty && (in_scope.nonEmpty || use.own.nonEmpty)
      } yield use
    (notes.map({ case (note, _) => Note(note) }) ::: uses).sortBy(_.range.start)
  }


  /* The facts a use may need: those of its notes, then its own. */
  private def slots(lemma: Lemma, use: Use): List[Rule] =
    use.notes.flatMap(_.facts).map(fact => Rule(fact, fact)) :::
      use.own.map { fact =>
        val text = Simp_Text.source(lemma.text, fact)
        Rule(text, text, Some(fact.head.range.start))
      }

  /* The theorem names of an answer property, None if unknown. */
  private def theorem_names(proof: Pide.Answer, property: String): Option[List[String]] =
    proof.get(property) match {
      case None | Some("*") => None
      case Some("-") => Some(Nil)
      case Some(names) => Some(Library.space_explode(' ', Symbol.encode(names)))
    }

  private def used(lemma: Lemma, use: Use, proof: Pide.Answer): List[Rule] =
    slots(lemma, use).zipWithIndex.flatMap { case (slot, i) =>
      theorem_names(proof, "used" + i) match {
        case Some(names) => names.map(name => slot.copy(name = name))
        case None => List(slot)
      }
    }

  /* A fact of which every theorem is kept stays whole. */
  private def compress(lemma: Lemma, use: Use, proof: Pide.Answer, rules: List[Rule]): List[Rule] =
    slots(lemma, use).zipWithIndex.flatMap { case (slot, i) =>
      val of_slot = rules.filter(rule => rule.fact == slot.fact && rule.own == slot.own)
      theorem_names(proof, "all" + i) match {
        case Some(all) if all.nonEmpty && all.forall(name => of_slot.exists(_.name == name)) => List(slot)
        case _ => of_slot
      }
    }

  /* All facts of a named note go back in under its name. */
  private def by_name(notes: List[Simp_Note], add: List[String]): List[String] =
    notes.foldLeft(add) { (names, note) =>
      note.name match {
        case Some(name) if note.facts.forall(names.contains) => names.filterNot(note.facts.contains) :+ name
        case _ => names
      }
    }

  private def methods(lemma: Lemma, use: Use, rules: List[Rule]): String = {
    val add = by_name(use.notes, rules.filter(_.own.isEmpty).map(_.name).distinct)
    def own(fact: List[Tok]): List[String] = rules.filter(_.own.contains(fact.head.range.start)).map(_.name)
    val edits = use.methods.flatMap(Simp_Text.rewrite(lemma.text, _, own, add))
    Lemma.edit(use.range.substring(lemma.text), use.range.start, edits)
  }


  /* The call narrowed, or the questions left to ask. */
  def narrow(lemma: Lemma, call: Call, key: String, timeout: Time, answers: Pide.Answers): Result =
    call match {
      case Note(note) =>
        Right(Lemma.edit(call.range.substring(lemma.text), call.range.start, note.attributes.map(_ -> "")))
      case use: Use =>
        val facts = slots(lemma, use).map(_.fact)
        val proof = Pide.Question(key + ":used", lemma.theory, use.step.goal.command, "linter_used_members",
          use.step.methods :: facts, timeout)
        answers.get(proof.key) match {
          case None => Left(List(proof))
          /* Its rules are unknown, so it gets all facts of the notes. */
          case Some(answer) if !answer.closes => Right(methods(lemma, use, slots(lemma, use)))
          case Some(answer) => narrow_use(lemma, use, answer, key, timeout, answers)
        }
    }

  /* Drop each rule the step can do without, if it can do without all of them together. */
  private def narrow_use(lemma: Lemma, use: Use, proof: Pide.Answer, key: String, timeout: Time,
      answers: Pide.Answers): Result = {
    val rules = used(lemma, use, proof)
    val limit = Time.ms(proof.ms * 2 max 1000 min timeout.ms)
    def text(rules: List[Rule]): String = methods(lemma, use, compress(lemma, use, proof, rules))
    def attempt(rules: List[Rule]): Pide.Question = {
      val methods = text(rules)
      Pide.Question(key + ":try:" + methods, lemma.theory, use.step.goal.command, "linter_try_del",
        methods :: use.notes.flatMap(_.facts), limit)
    }
    def missing(questions: List[Pide.Question]): List[Pide.Question] =
      questions.filterNot(question => answers.contains(question.key))
    def works(question: Pide.Question): Boolean = answers(question.key).closes

    val without =
      if (rules.length > max_tries) Nil else rules.map(rule => rule -> attempt(rules.filterNot(_ == rule)))
    missing(without.map(_._2)) match {
      case Nil =>
        val unneeded = without.collect({ case (rule, question) if works(question) => rule })
        val kept = rules.filterNot(unneeded.contains)
        val together = attempt(kept)
        if (unneeded.length < 2) Right(text(kept))
        else if (missing(List(together)).nonEmpty) Left(List(together))
        else Right(text(if (works(together)) kept else rules))
      case questions => Left(questions)
    }
  }
}
