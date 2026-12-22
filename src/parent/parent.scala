/* The linter_parent tool: for each session, the parent whose heap would hold the most of the
   theories it checks again, by their times in the build logs. */

package isabelle.isabelle_linter

import isabelle._

import java.io.{File => JFile}


object Parent {
  /* A theory that is not in a parent heap is checked again by every session that imports it. */
  sealed case class Suggestion(
    session: String,
    parent: String,
    stored: Double,
    foreign: Double,
    saved: Double,
    redundant: List[String],
    new_heap: Boolean,
    costs: Option[(History.Cost, History.Cost)] = None)   /* over the history, now and with the parent */


  /* The stored command time of one session, summed per theory file. */
  def read_log(store: Store, log_dir: Option[Path], session: String): Option[Map[String, Double]] =
    with_log(store, log_dir, session) { db =>
      val timings = Properties.uncompress(store.read_command_timings(db, session))
      timings.groupMapReduce(props => Properties.get(props, Markup.FILE).getOrElse(""))(
        Markup.Timing_Properties.Elapsed.get)(_ + _)
    }

  /* How long the session's build took, if the log has it. */
  def read_elapsed(store: Store, log_dir: Option[Path], session: String): Option[Double] =
    with_log(store, log_dir, session)(db =>
      store.read_session_timing(db, session).ml_timing.elapsed.seconds).filter(_ > 0)


  /* Every theory the session checked, also those whose commands were too quick to be stored. */
  def read_sources(store: Store, log_dir: Option[Path], session: String): List[String] = {
    val table = Store.private_data.Sources
    with_log(store, log_dir, session)(_.execute_query_statement(
      table.table.select(List(table.name), sql = table.where_equal(session)), List.from[String], _.string(table.name)))
      .getOrElse(Nil).filter(_.endsWith(".thy"))
  }

  /* Runs body on the database of one session's last build, if there is one. */
  private def with_log[A](store: Store, log_dir: Option[Path], session: String)(
      body: SQL.Database => A): Option[A] = {
    val db =
      log_dir match {
        case Some(dir) =>
          val path = dir + Path.basic(session).db
          if (path.is_file) Some(SQLite.open_database(path)) else None
        case None => store.try_open_database(session)
      }
    db.map(opened => using(opened)(body))
  }

  /* The session whose directory holds a theory file. */
  final class Homes(structure: Sessions.Structure) {
    private val cache = Synchronized(Map.empty[String, Option[String]])

    private def lookup(dir: JFile | Null): Option[String] =
      dir match {
        case null => None
        case d: JFile => structure.session_directories.get(d).orElse(lookup(d.getParentFile))
      }

    def apply(file: String): Option[String] =
      cache.change_result { homes =>
        val home = homes.getOrElse(file, lookup(Path.explode(file).expand.dir.canonical_file))
        (home, homes + (file -> home))
      }
  }


  /* The build log and the heap content of each session, read once. */
  final class Logs(structure: Sessions.Structure, store: Store, log_dir: Option[Path]) {
    private val logs = Synchronized(Map.empty[String, Option[Map[String, Double]]])
    private val heaps = Synchronized(Map.empty[String, Set[String]])

    def apply(session: String): Option[Map[String, Double]] =
      logs.change_result { cache =>
        val log = cache.getOrElse(session, read_log(store, log_dir, session))
        (log, cache + (session -> log))
      }

    private val builds = Synchronized(Map.empty[String, Option[Double]])

    /* Without a logged time, all commands one after another. */
    def elapsed(session: String): Double =
      builds.change_result { cache =>
        val time = cache.getOrElse(session, read_elapsed(store, log_dir, session))
        (time, cache + (session -> time))
      }.getOrElse(apply(session).getOrElse(Map.empty).values.sum)

    /* An interrupted build leaves an empty log. */
    def built(session: String): Boolean =
      apply(session).exists(log => log.nonEmpty || elapsed(session) > 0)

    /* The theory files in a session's heap: what it and its ancestors checked. */
    def heap(session: String): Set[String] =
      heaps.value.getOrElse(session, {
        val files = structure.build_requirements(List(session)).flatMap(apply(_).getOrElse(Map.empty).keys).toSet
        heaps.change(_ + (session -> files))
        files
      })

    private val checked = Synchronized(Map.empty[String, Set[String]])

    /* The theory files a session's build depends on, by absolute path as in a repository's history. */
    def sources(session: String): Set[String] =
      structure.build_requirements(List(session)).flatMap(name =>
        checked.change_result { cache =>
          val files = cache.getOrElse(name,
            read_sources(store, log_dir, name).map(Path.explode(_).expand.canonical_file.getPath.nn).toSet)
          (files, cache + (name -> files))
        }).toSet
  }


  def is_distribution(info: Sessions.Info): Boolean =
    info.dir.canonical_file.toPath.nn.startsWith(Path.explode("~~").canonical_file.toPath)

  /* Parents that keep every current ancestor and do not import the session: sessions it imports
     already, or distribution sessions. */
  def candidates(structure: Sessions.Structure, distribution: List[String], session: String): List[String] = {
    val ancestors = structure.build_requirements(List(session)).filterNot(_ == session).toSet
    val imported = structure.imports_requirements(List(session)).filterNot(_ == session)
    (imported ::: distribution).distinct.filter { parent =>
      !ancestors(parent) &&
      ancestors.subsetOf(structure.build_requirements(List(parent)).toSet) &&
      !structure.imports_graph.all_preds(List(parent)).contains(session)
    }
  }

  def suggest(
    structure: Sessions.Structure,
    distribution: List[String],
    logs: Logs,
    homes: Homes,
    session: String,
    history: Option[History] = None
  ): Option[Suggestion] =
    for (log <- logs(session)) yield {
      val ancestors = structure.build_requirements(List(session)).toSet
      val stored = log.values.sum

      /* Commands run in parallel, so the build gets shorter by the share of their time that is saved. */
      def cost(history: History, candidate: String, saved: Double): History.Cost = {
        val added =
          if (candidate.isEmpty) Nil
          else structure.build_requirements(List(candidate)).filterNot(ancestors)
        val left = if (stored > 0) 1 - saved / stored else 1.0
        history.cost(History.start_seconds + logs.elapsed(session) * left, logs.sources(session),
          added.map(name => History.Added(History.heap_seconds + logs.elapsed(name), logs.sources(name))))
      }

      val foreign = log.filter({ case (file, _) => !homes(file).contains(session) })
      val savings =
        for {
          candidate <- candidates(structure, distribution, session)
          if structure.build_requirements(List(candidate)).filterNot(ancestors).forall(logs.built)
        } yield {
          val heap = logs.heap(candidate)
          candidate -> foreign.iterator.collect({ case (file, seconds) if heap(file) => seconds }).sum
        }
      /* On a tie, the smaller heap wins. */
      val size = (candidate: String) => structure.build_requirements(List(candidate)).length
      val useful = savings.filter(_._2 > 0)
      val (parent, saved) =
        (history match {
          case None => useful.maxByOption({ case (candidate, seconds) => (seconds, -size(candidate)) })
          case Some(past) =>
            val current = cost(past, "", 0.0)
            useful.map(option => option -> cost(past, option._1, option._2))
              .filter({ case (_, next) => next.rebuilds > 0 && next.total < current.total })
              .minByOption({ case ((candidate, _), next) => (next.total, size(candidate)) }).map(_._1)
        }).getOrElse(("", 0.0))
      val chain = if (parent.isEmpty) Set.empty[String] else structure.build_requirements(List(parent)).toSet
      Suggestion(session, parent, stored, foreign.values.sum, saved,
        structure(session).imports.filter(chain),
        parent.nonEmpty && structure.build_graph.imm_succs(parent).isEmpty,
        history.map(past => (cost(past, "", 0.0), cost(past, parent, saved))))
    }


  /* the ROOT edit: the session header with the parent replaced */

  def root_edit(info: Sessions.Info, parent: String): String =
    (Position.File.unapply(info.pos), Position.Line.unapply(info.pos)) match {
      case (Some(file), Some(line)) =>
        val text = split_lines(File.read(Path.explode(file))).drop(line - 1).mkString("\n")
        val header = text.take(text.indexOf('+', text.indexOf('=')) + 1)
        val old = "=\\s*\"?" + java.util.regex.Pattern.quote(info.parent.getOrElse("")) + "\"?\\s*\\+"
        val edited = header.replaceFirst(old, java.util.regex.Matcher.quoteReplacement("= " + quote_name(parent) + " +"))
        file + ":" + line + ": " + edited.nn.replaceAll("\\s+", " ")
      case _ => "session " + info.name + " = " + quote_name(parent) + " +"
    }

  def quote_name(name: String): String =
    if (name.forall(c => c.isLetterOrDigit || c == '_' || c == '\'')) name else quote(name)


  def report(structure: Sessions.Structure, suggestions: List[Suggestion], min: Double, progress: Progress): Unit = {
    def secs(seconds: Double): String = Library.format(if (seconds < 10) "%.1f s" else "%.0f s", seconds)
    for (suggestion <- suggestions.sortBy(-_.saved) if suggestion.parent.nonEmpty && suggestion.saved >= min) {
      val info = structure(suggestion.session)
      progress.echo(suggestion.session + ": parent " + suggestion.parent + " instead of " +
        info.parent.getOrElse("-") + " saves " + secs(suggestion.saved) + " of " + secs(suggestion.foreign) +
        " re-checked (" + secs(suggestion.stored) + " stored)")
      progress.echo("  " + root_edit(info, suggestion.parent))
      if (suggestion.redundant.nonEmpty) {
        progress.echo("  now ancestors, may leave `sessions`: " + commas(suggestion.redundant))
      }
      for ((now, next) <- suggestion.costs) {
        progress.echo("  " + secs(next.yearly) + " of builds a year instead of " + secs(now.yearly) +
          ", after " + secs(next.first) + " for the new heaps")
      }
      if (suggestion.new_heap) progress.echo("  " + suggestion.parent + " will store a heap")
    }
    val stored = suggestions.map(_.stored).sum
    val foreign = suggestions.map(_.foreign).sum
    val saved = suggestions.map(_.saved).sum
    progress.echo("\n" + suggestions.length + " sessions, " + secs(stored) + " stored, " + secs(foreign) +
      " re-checked (" + Census.share(foreign, stored) + "), " + secs(saved) + " saved by a new parent (" +
      Census.share(saved, stored) + ")")
  }


  def write_tsv(path: Path, structure: Sessions.Structure, suggestions: List[Suggestion]): Unit = {
    val lines =
      for (suggestion <- suggestions)
      yield List(suggestion.session, structure(suggestion.session).parent.getOrElse(""), suggestion.parent,
        suggestion.stored, suggestion.foreign, suggestion.saved, suggestion.new_heap).mkString("\t") +
        suggestion.costs.map({ case (now, next) => List("", now.yearly, next.first, next.yearly).mkString("\t") }).getOrElse("")
    val history = if (suggestions.exists(_.costs.isDefined)) "\tyearly\tnew_first\tnew_yearly" else ""
    File.write(path, ("session\tparent\tnew_parent\tstored\tforeign\tsaved\tnew_heap" + history :: lines).mkString("", "\n", "\n"))
  }


  val parent_tool: Isabelle_Tool =
    Isabelle_Tool("linter_parent", "suggest parent sessions that save re-checked theories", Scala_Project.here,
      { args =>
        val dirs = new scala.collection.mutable.ListBuffer[Path]
        val select_dirs = new scala.collection.mutable.ListBuffer[Path]
        var log_dir: Option[Path] = None
        var output: Option[Path] = None
        var min = 1.0
        var years = 2.0
        var repository: Option[Path] = None
        var options = Options.init()

        val getopts = Getopts("""
Usage: isabelle linter_parent [OPTIONS] [SESSIONS]

  Options are:
    -D DIR       include session directory and select its sessions
    -H DIR       choose by the commits of the git or Mercurial repository at DIR
    -L DIR       read the log databases from DIR (default: the heap store)
    -O FILE      also write every session's suggestion to FILE (TSV)
    -Y YEARS     how much of the history -H reads, up to its last commit (default: 2)
    -d DIR       include session directory
    -m SECONDS   show suggestions that save at least this much (default: 1)
    -o OPTION    override Isabelle system OPTION (via NAME=VAL or NAME)

  For SESSIONS and the sessions of each -D DIR (default: every session with
  a log database), read which theories isabelle build checked and how long
  each took, and suggest the parent that saves the most time on theories of
  other sessions: a theory outside the parent heaps is checked again in each
  session that imports it. The new parent keeps every current ancestor and
  does not import the session.

  With -H, assume that you rebuild the session after each commit that affects
  it and build the new heaps yourself. Estimate how long you wait for the first
  build and one year from the logged build times, and suggest the parent with
  the shortest wait, or none if the current parent's is shorter.
  Leave -H out if something else keeps the heaps built.

  Build with -o build_timing_threshold=0.01.
""",
          "D:" -> (arg => select_dirs += Path.explode(arg)),
          "H:" -> (arg => repository = Some(Path.explode(arg))),
          "L:" -> (arg => log_dir = Some(Path.explode(arg))),
          "O:" -> (arg => output = Some(Path.explode(arg))),
          "Y:" -> (arg => years = Value.Double.parse(arg)),
          "d:" -> (arg => dirs += Path.explode(arg)),
          "m:" -> (arg => min = Value.Double.parse(arg)),
          "o:" -> (arg => options = options + arg))

        val more_args = getopts(args)
        if (years <= 0) error("Bad number of years: " + years)
        val store = Store(options)
        val structure = Sessions.load_structure(options, dirs = (dirs ++ select_dirs).toList)
        val logs = new Logs(structure, store, log_dir)
        val names =
          (more_args ::: Census.selected(options, dirs.toList, select_dirs.toList)) match {
            case Nil => structure.build_topological_order.filter(logs(_).isDefined)
            case sessions => structure.check_sessions(sessions); sessions.distinct
          }

        val homes = new Homes(structure)
        val distribution = structure.build_topological_order.filter(session => is_distribution(structure(session)))
        val history = repository.map(History.read(_, years))
        val suggestions = names.flatMap(suggest(structure, distribution, logs, homes, _, history))
        report(structure, suggestions, min, new Console_Progress())
        output.foreach(write_tsv(_, structure, suggestions))
      })
}
