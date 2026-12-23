/* Facts, method arguments and assumptions in the tokens of a command, and the tidying of a text
   after a deletion. */

package isabelle.isabelle_linter

import isabelle._


object Syntax {
  val fact_commands: Set[String] = Set("using", "unfolding", "from", "with")
  val method_commands: Set[String] = Set("by", "apply", "proof")

  /* These go with the `have` after them. */
  val lead_ins: Set[String] = Set("then", "from", "with", "moreover")

  val calculation: Set[String] = Set("also", "finally", "moreover", "ultimately")

  val fact_methods: Set[String] = Set("metis", "meson", "smt", "argo")
  val fact_sections: Set[String] = Set("add", "simp", "intro", "elim", "dest", "iff", "split", "cong", "only")

  /* A keyword left without arguments. */
  val empty_keyword: String =
    "\\b(assumes|using|unfolding|from|with)\\s+" +
      "(?=(shows|obtains|by|apply|proof|using|unfolding|have|show|hence|thus|obtain)\\b)"

  /* A section like `add:` left before a closing paren. */
  val empty_section: String = "\\s+\\w+!?:\\s*(?=\\))"

  /* `by (simp)` left after removing all its facts becomes `by simp`. */
  val bare_method: String = "\\b(by|apply)\\s+\\((\\w+)\\)"

  def tidy(s: String): String =
    s.replaceAll(empty_keyword, "").nn.replaceAll(empty_section, "").nn.replaceAll(bare_method, "$1 $2").nn

  /* A fact is a name, an optional (selection) and optional [attributes]. */

  def is_fact_start(t: Tok): Boolean =
    (t.token.is_name && !t.token.is_keyword) ||
      t.token.kind == Token.Kind.CARTOUCHE ||
      t.token.kind == Token.Kind.ALT_STRING

  def take_fact(toks: List[Tok]): (List[Tok], List[Tok]) = {
    val name = toks.head
    val (selection, after_selection) =
      toks.tail match {
        case t :: _ if t.is("(") && t.range.start == name.range.stop => take_group(toks.tail, "(", ")")
        case rest => (Nil, rest)
      }
    val (attributes, rest) =
      after_selection match {
        case t :: _ if t.is("[") => take_group(after_selection, "[", "]")
        case rest => (Nil, rest)
      }
    (name :: selection ::: attributes, rest)
  }

  /* Without the document tags in front, as in `by %invisible simp`. */
  def skip_tags(toks: List[Tok]): List[Tok] =
    if (toks.headOption.exists(_.is("%"))) skip_tags(toks.drop(2)) else toks

  def take_group(toks: List[Tok], open: String, close: String): (List[Tok], List[Tok]) = {
    var depth = 0
    val closing = toks.indexWhere { t =>
      if (t.is(open)) depth += 1 else if (t.is(close)) depth -= 1
      depth == 0
    }
    if (closing < 0) (toks, Nil) else toks.splitAt(closing + 1)
  }


  def fact_items(toks: List[Tok]): List[List[Tok]] =
    toks match {
      case Nil => Nil
      case t :: _ if is_fact_start(t) =>
        val (item, rest) = take_fact(toks)
        item :: fact_items(rest)
      case _ :: rest => fact_items(rest)
    }


  /* The arguments of a fact method, or the facts of a section like `simp add:` and its header. */
  sealed case class Fact_List(header: Option[Tok], items: List[List[Tok]])

  def method_facts(toks: List[Tok]): List[List[Tok]] = method_fact_lists(toks).flatMap(_.items)

  def method_fact_lists(toks: List[Tok]): List[Fact_List] = {
    val lists = new scala.collection.mutable.ListBuffer[Fact_List]
    val items = new scala.collection.mutable.ListBuffer[List[Tok]]
    var header: Option[Tok] = None
    var rest = toks
    var depth = 0
    var method_start = true
    var listing: Option[Int] = None   /* the paren depth of the current list of facts */

    def start(depth: Option[Int], first: Option[Tok]): Unit = {
      if (items.nonEmpty) lists += Fact_List(header, items.toList)
      items.clear()
      listing = depth
      header = first
    }

    while (rest.nonEmpty) {
      val t = rest.head
      section_header(rest, method_start) match {
        case Some((name, length)) =>
          start(if (fact_sections(name)) Some(depth) else None, Some(t))
          rest = rest.drop(length)

        case None if t.token.is_name && fact_methods(t.source) =>
          start(Some(depth), None)
          rest = skip_options(rest.tail)

        case None if listing.contains(depth) && is_fact_start(t) =>
          val (item, after) = take_fact(rest)
          items += item
          rest = after

        case None =>
          if (t.is("(")) depth += 1
          else if (t.is(")")) depth -= 1
          if (listing.exists(d => depth < d) || (listing.contains(depth) && separators(t.source))) start(None, None)
          rest = rest.tail
      }
      method_start = t.is("(") || separators(t.source)
    }
    start(None, None)
    lists.toList
  }

  private val separators = Set(",", ";", "|", "+", "?")

  private val modifiers = Map(
    "simp" -> Set("add", "del", "flip", "only"),
    "cong" -> Set("add", "del"),
    "iff" -> Set("add", "del"),
    "split" -> Set("del"))

  /* In `auto simp add: a` the header includes `simp`. In `simp add: a` it is the method.
     A header like `simp del:` ends the preceding list even though we don't try its facts. */
  private def section_header(toks: List[Tok], method_start: Boolean): Option[(String, Int)] =
    toks match {
      case modifier :: kind :: colon :: _
        if !method_start && colon.is(":") && modifiers.get(modifier.source).exists(_(kind.source)) =>
          Some((kind.source, 3))
      case name :: colon :: _ if name.token.is_name && colon.is(":") => Some((name.source, 2))
      case name :: bang :: colon :: _ if name.token.is_name && bang.is("!") && colon.is(":") => Some((name.source, 3))
      case _ => None
    }

  /* The options of a method, like (verit) in `smt (verit)`. */
  private def skip_options(toks: List[Tok]): List[Tok] =
    toks match {
      case t :: _ if t.is("(") => take_group(toks, "(", ")")._2
      case _ => toks
    }


  /* Each clause with its deletion range, which takes `assumes` or an `and` with it, and the range
     of all clauses with `assumes`. */
  def assumptions(toks: List[Tok]): List[(List[Tok], Text.Range, Text.Range)] = {
    def keyword(t: Tok, names: String*): Boolean = t.token.is_keyword && names.exists(t.is)

    val start = toks.indexWhere(keyword(_, "assumes"))
    val stop = toks.indexWhere(keyword(_, "shows", "obtains"), start max 0)
    if (start < 0 || stop < 0) return Nil

    val clauses = split_and(toks.slice(start + 1, stop))
    if (clauses.isEmpty) return Nil
    def after(t: Tok): Tok = toks(toks.indexOf(t) + 1)
    val from = if (start > 0) toks(start - 1).range.stop else toks(start).range.start
    val whole = Text.Range(from, clauses.last.last.range.stop)

    clauses.zipWithIndex.map {
      case (clause, _) if clauses.length == 1 => (clause, whole, whole)
      case (clause, 0) => (clause, Text.Range(toks(start).range.stop, after(clause.last).range.stop), whole)
      case (clause, k) => (clause, Text.Range(clauses(k - 1).last.range.stop, clause.last.range.stop), whole)
    }
  }

  def split_and(toks: List[Tok]): List[List[Tok]] =
    toks.foldRight(List(List.empty[Tok])) { (t, acc) =>
      if (t.is("and") && t.token.is_keyword) Nil :: acc else (t :: acc.head) :: acc.tail
    }.filter(_.nonEmpty)
}
