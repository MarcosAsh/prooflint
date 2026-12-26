/* Cheaper forms of a definition, a `datatype` with fewer plugins or `primrec` for `fun`, and what
   later text needs that they lose. */

package isabelle.isabelle_linter

import isabelle._

import scala.util.matching.Regex


object Definitions {
  /* The word `fun`, or the empty range where a datatype's first option goes. */
  def range(definition: Lemma): Option[Text.Range] = {
    val cmd = definition.cmds.head
    val group = options_group(cmd)
    if (cmd.name == "fun") {
      /* `fun (in loc)` keeps its target. `(domintros)` and the like have no cheaper form. */
      if (group.isEmpty || group(1).is("in")) Some(cmd.tokens.head.range) else None
    }
    else if (group.exists(_.is("plugins"))) None
    else Some(Text.Range(group.headOption.map(_.range.stop).getOrElse(cmd.body.head.range.start)))
  }

  /* Best first. Slow, as it searches the later texts. */
  def replacements(definition: Lemma): List[String] =
    if (definition.cmds.head.name == "fun") List("primrec") else without_plugins(definition)

  def names(definition: Lemma): List[String] =
    if (definition.cmds.head.name == "fun") functions(definition.cmds.head)
    else constructors(definition.cmds.head)

  private def options_group(cmd: Cmd): List[Tok] =
    cmd.body match {
      case t :: u :: _ if t.is("(") && (cmd.name == "fun" || u.is("plugins") || u.is("discs_sels")) =>
        Syntax.take_group(cmd.body, "(", ")")._1
      case _ => Nil
    }


  /* datatype */

  private val plugins: List[String] = List("code", "extraction", "lifting", "quickcheck", "size", "transfer")

  private val transfer_words = """transfer|lifting|lift_definition|parametric|quotient|\brel_|corec""".r

  /* Later text that may use a plugin's content without naming it. */
  private val unnamed_uses: Map[String, Regex] = Map(
    "code" -> """(\b|_)code|\bCode|\b(value|eval|normalization|approximation|derive)\b""".r,
    "extraction" -> """\b(extract|realizers?|realizability)\b|Extraction""".r,
    "lifting" -> transfer_words,
    "quickcheck" -> """[Qq]uickcheck|\b(nitpick|try|random|exhaustive|narrowing|bounded_forall)\b""".r,
    "size" -> """\b(size\w*|\w+_size|lexicographic_order|size_change|measures?|termination|relation)\b""".r,
    "transfer" -> transfer_words)

  /* All plugins that may go, else all but one of them, as a run can still find a use by name. */
  private def without_plugins(definition: Lemma): List[String] = {
    val (start, stop) = if (options_group(definition.cmds.head).isEmpty) ("(", ") ") else ("", ", ")
    val unneeded = plugins.filterNot(needed(definition))
    (unneeded :: unneeded.map(plugin => unneeded.filterNot(_ == plugin)))
      .map(with_generators).filter(_.nonEmpty).distinct
      .map(delete => start + plugins_del(delete) + stop)
  }

  /* quickcheck's generators are code. */
  private def with_generators(delete: List[String]): List[String] =
    if (delete.contains("quickcheck")) delete else delete.filterNot(_ == "code")

  /* quickcheck is also a command, so it needs quotes. */
  private def plugins_del(delete: List[String]): String =
    "plugins del: " + delete.map(plugin => if (plugin == "quickcheck") quote(plugin) else plugin).mkString(" ")

  /* A nesting datatype needs all plugins, a fun on the type needs size. */
  private def needed(definition: Lemma): String => Boolean = {
    val later = definition.later
    val mentions = Downstream.words(names(definition))
    def on_it(commands: Set[String]): Boolean =
      mentions.exists(Downstream.find(Downstream.commands(later, commands), _).isDefined)
    val nested = on_it(Set("datatype", "codatatype"))
    val recursion = on_it(Set("fun", "function"))
    plugin => nested || (plugin == "size" && recursion) ||
      Downstream.find(later, unnamed_uses(plugin)).isDefined
  }

  /* The type and constructor names of each spec of `t = C1 ... | C2 ... and u = ...`. */
  private def constructors(cmd: Cmd): List[String] = {
    val body = cmd.body.drop(options_group(cmd).length)
    val specs = Syntax.split_and(body.takeWhile(t => !(t.token.is_keyword && (t.is("for") || t.is("where")))))
    specs.flatMap { spec =>
      val (lhs, rhs) = spec.span(!_.is("="))
      lhs.filter(_.token.is_ident).lastOption.map(_.source).toList ::: alternatives(rhs.drop(1)).flatMap(constructor)
    }.distinct
  }

  private def alternatives(toks: List[Tok]): List[List[Tok]] = {
    var depth = 0
    toks.foldRight(List(List.empty[Tok])) { (t, acc) =>
      if (t.is(")")) depth += 1 else if (t.is("(")) depth -= 1
      if (depth == 0 && t.is("|")) Nil :: acc else (t :: acc.head) :: acc.tail
    }.filter(_.nonEmpty)
  }

  /* An alternative is `C args` or `disc: C args`, where C may be a string with a mixfix after it. */
  private def constructor(alternative: List[Tok]): List[String] =
    (alternative match {
      case disc :: colon :: ctor :: _ if colon.is(":") => List(disc.source, ctor.source)
      case ctor :: _ => List(ctor.source)
      case Nil => Nil
    }).map(Library.perhaps_unquote).filter(_.nonEmpty)


  /* fun */

  /* f, g of `fun f :: ... and g where`, and f_g, which names their joint facts. */
  private def functions(cmd: Cmd): List[String] = {
    val specs = cmd.body.drop(options_group(cmd).length).takeWhile(t => !(t.token.is_keyword && t.is("where")))
    val functions = Syntax.split_and(specs).map(spec => Library.perhaps_unquote(spec.head.source))
    if (functions.length > 1) functions :+ functions.mkString("_") else functions
  }


  /* What later text needs of the definition as written, from the answer to linter_definition_runs. */
  def obstacle(definition: Lemma, answer: Pide.Answer): Option[String] = {
    val later = definition.later
    def facts(name: String): List[String] =
      Library.space_explode(' ', Symbol.encode(answer.get(name).getOrElse(""))).filter(_.nonEmpty)
    def named(names: List[String]): Option[String] =
      Downstream.words(names).flatMap(Downstream.find(later, _)).map(word => "`" + word + "` later")

    if (definition.cmds.head.name != "fun") named(facts("missing"))
    else {
      /* Any other changed simp rule can change a later simp call. */
      val (simps, others) = facts("differ").partition(_.endsWith("simps"))
      def selected(fact: String): Option[String] =
        Downstream.find(later, ("(?<![\\w'])" + Regex.quote(fact) + "\\(").r)
      def fun_cases: Option[String] =
        Downstream.words(names(definition))
          .flatMap(Downstream.find(Downstream.commands(later, Set("fun_cases")), _)).map(_ => "`fun_cases` later")
      if (simps.nonEmpty) Some("proves other " + simps.mkString(", "))
      else named(facts("missing") ::: others) orElse fun_cases orElse
        facts("reordered").flatMap(selected).headOption.map(word => "`" + word + "` later, in another order")
    }
  }
}
