/* Commands like nitpick or value that prove nothing but run on every build, with their times from
   the check and what to delete. */

package isabelle.isabelle_linter

import isabelle._


object Diagnostic_Commands {
  /* Proof and counterexample search is only of use while writing a proof, so -F deletes it. */
  val exploration: Set[String] =
    Set("nitpick", "nunchaku", "refute", "quickcheck", "sledgehammer", "try", "try0", "solve_direct",
      "find_theorems", "find_consts", "find_unused_assms", "sketch", "explore", "sketch_subgoals")

  /* These compute, compile or check something, and may be meant as tests, so they are never deleted. */
  val tests: Set[String] =
    Set("export_code", "value", "values", "values_prolog", "test_code", "approximate", "real_limit",
      "real_expansion", "ML_val", "ML_command", "compile_generated_files", "export_generated_files",
      "scala_build_generated_files")


  /* By keyword kind; export_code is a declaration, but no proof can use what it generates. */
  def diagnostic(cmd: Cmd): Boolean = cmd.kind == Keyword.DIAG || cmd.name == "export_code"

  /* `nitpick [expect = genuine]` fails the build when it finds nothing, so it is a test; so,
     roughly, is every nitpick of a session with `nitpick_params [expect = ...]`. */
  def expecting(cmds: List[Cmd]): Set[String] =
    cmds.filter(c => c.name.endsWith("_params") && expects(c)).map(_.name.stripSuffix("_params")).toSet

  def expects(cmd: Cmd): Boolean = cmd.body.exists(_.is("expect"))

  /* Exploration, test, or noise, which only prints. */
  def category(cmd: Cmd, expected: Set[String]): String =
    if (tests(cmd.name)) "test"
    else if (exploration(cmd.name) && (expects(cmd) || expected(cmd.name))) "test"
    else if (exploration(cmd.name)) "exploration"
    else "noise"


  /* The time PIDE took for the command when the session was checked. */
  def time(snapshot: Document.Snapshot, cmd: Cmd): Time =
    snapshot.state.command_status(snapshot.version, cmd.command).timings.sum(Date.now())

  /* deletions */

  /* A lemma that only explores: its statement, exploration commands, then `oops`. */
  def exploring(lemma: Lemma, expected: Set[String]): Boolean =
    lemma.cmds.length > 2 && lemma.cmds.last.name == "oops" &&
      lemma.cmds.tail.init.forall(c => diagnostic(c) && category(c, expected) == "exploration")

  /* start to stop, with the whole line if nothing else is on it, else with the space before or after. */
  def deletion(text: String, start: Int, stop: Int): Text.Range = {
    val line_start = text.lastIndexOf('\n', start - 1) + 1
    val line_stop = text.indexOf('\n', stop) match { case -1 => text.length case i => i + 1 }
    val before = text.substring(line_start, start).nn.isBlank
    val after = text.substring(stop, line_stop).nn.isBlank
    if (before && after) Text.Range(line_start, line_stop)
    else if (before) Text.Range(start, spaces_after(text, stop))
    else Text.Range(spaces_before(text, start), stop)
  }

  private def spaces_after(text: String, i: Int): Int =
    text.indexWhere(_ != ' ', i) match { case -1 => text.length case j => j }

  private def spaces_before(text: String, i: Int): Int = text.lastIndexWhere(_ != ' ', i - 1) + 1

  /* The command, or the whole lemma if it only explores. */
  def delete(lemma: Lemma, cmd: Cmd, expected: Set[String]): Text.Range = {
    val (start, stop) =
      if (exploring(lemma, expected)) (lemma.start, lemma.cmds.last.span_stop)
      else (cmd.range.start, cmd.span_stop)
    deletion(lemma.text, start, stop)
  }
}
