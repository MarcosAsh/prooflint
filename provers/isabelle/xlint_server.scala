/* The Isabelle server of xlint, speaking xlint/src/protocol.rs as JSON lines on stdin and stdout.
   It checks a theory, or all of a session's, in a headless PIDE session and answers each batch of
   questions as overlays at once. */

package isabelle.isabelle_linter

import isabelle._

import java.io.{FileDescriptor, FileOutputStream, PrintStream}
import java.util.concurrent.{LinkedBlockingQueue, TimeUnit}


object Xlint_Server {
  /* xlint's offsets are bytes of the file on disk, but the prover's text spells a raw Unicode
     character as a symbol like \<epsilon>, and counts UTF-16 chars. */
  final class Offsets(val file: String) {
    val text: String = Symbol.encode(file)
    private val raw: Set[Symbol.Symbol] = Symbol.iterator(file).filter(s => Symbol.encode(s) != s).toSet
    private val escaped: Set[Symbol.Symbol] = Symbol.iterator(file).filter(s => Symbol.decode(s) != s).toSet
    private val utf8 = UTF8.bytes(file)

    /* The byte of each offset of text; the chars of one symbol share its first byte. */
    private val bytes: Array[Int] = {
      val result = new Array[Int](text.length + 1)
      var offset = 0
      var byte = 0
      for (symbol <- Symbol.iterator(file)) {
        val length = Symbol.encode(symbol).length
        for (k <- 0 until length) result(offset + k) = byte
        offset += length
        byte += UTF8.bytes(symbol).length
      }
      result(offset) = byte
      result
    }

    def byte(offset: Text.Offset): Int = bytes(offset)

    def range(range: Text.Range): JSON.Object.T =
      JSON.Object("start" -> bytes(range.start), "stop" -> bytes(range.stop))

    def source(range: Text.Range): String =
      new String(utf8, bytes(range.start), bytes(range.stop) - bytes(range.start), UTF8.charset)

    /* Raw only if the file never escapes the symbol. */
    def spell(s: String): String =
      Symbol.iterator(s).map { symbol =>
        val char = Symbol.decode(symbol)
        if (raw(char) && !escaped(symbol)) char else symbol
      }.mkString

    /* The first offset at or after the byte. */
    private def offset(byte: Int): Text.Offset = {
      var (low, high) = (0, bytes.length)
      while (low < high) {
        val mid = (low + high) / 2
        if (bytes(mid) < byte) low = mid + 1 else high = mid
      }
      low
    }

    private def symbol_start(byte: Int): Text.Offset = {
      val i = offset(byte)
      if (bytes(i) == byte) i else offset(bytes(i - 1))
    }

    private def check(byte: Long): Int =
      if (byte < 0 || byte > utf8.length) error("Byte " + byte + " is outside the file")
      else if (byte < utf8.length && (utf8(byte.toInt) & 0xC0) == 0x80) error("Byte " + byte + " is inside a character")
      else byte.toInt

    /* An edit that cuts a symbol like \<forall> replaces the whole symbol. */
    def edit(start: Long, stop: Long, replacement: String): (Text.Range, String) = {
      val (from, to) = (check(start), check(stop))
      if (from > to) error("Bad range " + start + ".." + stop)
      val range = Text.Range(symbol_start(from), offset(to))
      def slice(i: Int, j: Int): String = new String(utf8, i, j - i, UTF8.charset)
      range -> Symbol.encode(slice(bytes(range.start), from) + replacement + slice(to, bytes(range.stop)))
    }
  }


  /* reading the theory */

  def lemma_name(lemma: Lemma): String =
    lemma.cmds.head.body match {
      case name :: next :: _ if name.token.is_name && (next.is(":") || next.is("[")) => name.source
      case _ => ""
    }

  def steps(lemma: Lemma, options: Options): List[Step] =
    lemma.steps ::: (if (options.bool("faster_step_open")) lemma.open_steps else Nil)

  /* A step is the methods of a command, so that candidates are methods too. A lemma that fails may
     have a `by` without methods, so it gets neither steps nor pieces. */
  def decl(key: String, lemma: Lemma, offsets: Offsets, options: Options): JSON.T = {
    val found =
      (if (lemma.ok) steps(lemma, options) else Nil).map { step =>
        JSON.Object("kind" -> step.kind, "text" -> offsets.source(step.range), "range" -> offsets.range(step.range),
          "line" -> lemma.line(step.cmd.range.start),
          "candidates" -> Faster_Step.candidates(step).map(method => offsets.spell(step.spaced(lemma.text, method))))
      }
    val pieces =
      (if (lemma.ok) lemma.pieces else Nil).map { piece =>
        JSON.Object("kind" -> piece.kind, "text" -> offsets.spell(piece.text), "line" -> piece.line,
          "range" -> offsets.range(piece.range)) ++ piece.whole.map(whole => "whole" -> offsets.range(whole))
      }
    val simps =
      (if (lemma.ok) Simp_Scope.calls(lemma) else Nil).map(call =>
        JSON.Object("text" -> offsets.source(call.range), "range" -> offsets.range(call.range),
          "line" -> lemma.line(call.range.start)))
    JSON.Object("key" -> key, "name" -> lemma_name(lemma), "kind" -> "theorem", "ok" -> lemma.ok,
      "range" -> offsets.range(Text.Range(lemma.start, lemma.stop)), "line" -> lemma.line,
      "steps" -> found, "simps" -> simps, "pieces" -> pieces)
  }

  def definition_decl(key: String, definition: Lemma, range: Text.Range, offsets: Offsets): JSON.T = {
    val piece =
      JSON.Object("kind" -> "command", "text" -> definition.cmds.head.name, "line" -> definition.line,
        "range" -> offsets.range(range))
    JSON.Object("key" -> key, "name" -> Definitions.names(definition).headOption.getOrElse(""),
      "kind" -> "definition", "ok" -> true, "line" -> definition.line,
      "range" -> offsets.range(Text.Range(definition.start, definition.stop)), "pieces" -> List(piece))
  }

  /* The session that has the file among its own theories, if any, from those whose directories
     hold it, deepest first. */
  def session_of(options: Options, structure: Sessions.Structure, file: Path,
      progress: Progress): Option[(String, Document.Node.Name, Sessions.Deps)] = {
    val canonical = file.canonical_file
    val dirs =
      structure.session_directories.toList.map(_.swap) :::
        structure.build_topological_order.map(name => name -> structure(name).dir.canonical_file)
    def under(name: String): Boolean =
      dirs.exists({ case (owner, dir) => owner == name && canonical.toPath.nn.startsWith(dir.toPath) })
    val candidates =
      structure.build_topological_order.filter(under).sortBy(name => - structure(name).dir.canonical.implode.length)
    candidates.iterator.flatMap { name =>
      val deps = Sessions.deps(structure.selection(name), progress = progress)
      deps(name).proper_session_theories.find(_.path.canonical_file == canonical).map((name, _, deps))
    }.nextOption()
  }


  /* answering */

  type Answer = JSON.T

  def answer(key: String, verdict: String, ms: List[Long] = Nil, message: String = "",
      suggestions: List[String] = Nil, goal: String = ""): Answer =
    JSON.Object("key" -> key, "verdict" -> verdict, "ms" -> ms, "message" -> message, "goal" -> goal,
      "suggestions" -> suggestions)

  /* next maps the answers so far to the final answer, or to what is still to ask. */
  sealed case class Plan(key: String, serial: Boolean, next: Pide.Answers => Either[List[Pide.Question], Answer])

  object Plan {
    def once(key: String, serial: Boolean, questions: List[Pide.Question])(answer: Pide.Answers => Answer): Plan =
      Plan(key, serial, answers =>
        if (questions.forall(question => answers.contains(question.key))) Right(answer(answers)) else Left(questions))

    def answered(key: String, answer: Answer): Plan = Plan(key, false, _ => Right(answer))
  }

  def timed(key: String, answer: Pide.Answer): Answer =
    Xlint_Server.answer(key, answer.verdict,
      ms = answer.get("runs").toList.flatMap(Library.space_explode(',', _)).flatMap(Value.Long.unapply),
      message = answer.get("message").getOrElse(""), goal = answer.get("goal").getOrElse(""))

  final class Loaded(val offsets: Offsets, val decls: Map[String, Lemma], definitions: Set[String],
      val snapshot: Document.Snapshot, val expected: Set[String]) {
    val cmds = Cmd.read(snapshot.node)

    def is_definition(key: String): Boolean = definitions(key)

    def response(options: Options): JSON.Object.T = {
      val found =
        decls.toList.sortBy(_._2.start).flatMap({ case (key, lemma) =>
          if (!is_definition(key)) Some(decl(key, lemma, offsets, options))
          else Definitions.range(lemma).map(definition_decl(key, lemma, _, offsets)) })
      JSON.Object("response" -> "loaded", "diagnostics" -> diagnostics, "commands" -> commands, "decls" -> found)
    }

    def diagnostics: List[JSON.T] = {
      val lines = Lines(offsets.text)
      val owners = decls.values.toList.flatMap(l => l.cmds.map(_.command.id -> l)).toMap
      for (cmd <- cmds.drop(1) if Diagnostic_Commands.diagnostic(cmd)) yield {
        val category = Diagnostic_Commands.category(cmd, expected)
        val range = owners.get(cmd.command.id) match {
          case Some(lemma) if category == "exploration" => Diagnostic_Commands.delete(lemma, cmd, expected)
          case _ => Diagnostic_Commands.deletion(offsets.text, cmd.range.start, cmd.span_stop)
        }
        JSON.Object("name" -> cmd.name, "text" -> Library.trim_line(offsets.source(cmd.range).takeWhile(_ != '\n')),
          "category" -> category, "line" -> lines.line(cmd.range.start),
          "range" -> offsets.range(range), "ms" -> Diagnostic_Commands.time(snapshot, cmd).ms)
      }
    }

    def commands: List[JSON.T] =
      cmds.map(cmd => JSON.Object("kind" -> cmd.name, "text" -> offsets.source(cmd.range),
        "range" -> offsets.range(cmd.range), "ms" -> Diagnostic_Commands.time(snapshot, cmd).ms))
  }

  /* Overlays are keyed by tag, as a client key may look like another's internal one. */
  def plan(loaded: Loaded, question: JSON.T, tag: String, options: Options): Plan = {
    def get[A](name: String, value: (JSON.T, String) => Option[A]): A =
      value(question, name).getOrElse(error("Question without " + name))
    val key = get("key", JSON.string)
    val ask = get("do", JSON.string)
    val runs = JSON.long(question, "runs").getOrElse(1L) max 1L
    val run_ms = get("timeout_ms", JSON.long) max 1L
    val serial = JSON.bool(question, "serial").getOrElse(false)
    val decl = get("decl", JSON.string)
    val lemma = loaded.decls.getOrElse(decl, error("Unknown declaration"))
    def step: Step = steps(lemma, options).lift(get("step", JSON.int)).getOrElse(error("Unknown step"))

    /* The time limit is per run. The original may run once too, and is then compared. */
    def repeated(function: String, at: Command, texts: String*)(answer: Pide.Answer => Answer): Plan = {
      val args = List(runs.toString, run_ms.toString) ::: texts.toList
      val asked = Pide.Question(tag, lemma.theory, at, function, args, Time.ms(run_ms * (runs + 2)), serial)
      Plan.once(key, serial, List(asked))(answers => answer(answers(tag)))
    }

    /* An edited definition only closes if later text can still use it. */
    def definition(answer: Pide.Answer): Answer =
      (if (answer.closes) Definitions.obstacle(lemma, answer) else None) match {
        case Some(why) => Xlint_Server.answer(key, "fails", message = why)
        case None => timed(key, answer)
      }

    ask match {
      case "run" =>
        val edits =
          JSON.list(question, "edits", Some(_)).getOrElse(error("Run without edits")).map { edit =>
            val range = JSON.value(edit, "range").getOrElse(error("Edit without range"))
            def byte(name: String): Long = JSON.long(range, name).getOrElse(error("Bad range"))
            loaded.offsets.edit(byte("start"), byte("stop"), JSON.string(edit, "text").getOrElse(""))
          }.sortBy(_._1.start)
        if (edits.zip(edits.drop(1)).exists({ case ((a, _), (b, _)) => a.stop > b.start }))
          error("Edits overlap")
        if (edits.exists({ case (range, _) => range.start < lemma.start || range.stop > lemma.stop }))
          Plan.answered(key, answer(key, "fails", message = "edit outside the declaration"))
        else if (loaded.is_definition(decl))
          repeated("linter_definition_runs", lemma.before.command, lemma.replace_all(edits), lemma.source)(
            if (edits.isEmpty) timed(key, _) else definition)
        else repeated("linter_run_runs", lemma.before.command,
          lemma.named(lemma.replace_all(edits)), lemma.named(lemma.source))(timed(key, _))

      case "stats" if Simp_Hygiene.available =>
        val q = Pide.Question(tag, lemma.theory, lemma.before.command, "linter_rule_stats",
          List(lemma.named(lemma.source)), Time.ms(run_ms))
        Plan.once(key, serial, List(q)) { answers =>
          val rules = Simp_Hygiene.rules(answers(tag))
          JSON.Object("key" -> key, "verdict" -> (if (rules.isDefined) "closes" else "fails"),
            "rules" -> rules.getOrElse(Nil).map(rule =>
              JSON.Object("name" -> rule.name, "tried" -> rule.tried, "used" -> rule.used)))
        }

      case "step" =>
        val methods = Symbol.encode(get("text", JSON.string))
        if (step.kind == "by") repeated("linter_try_runs", step.goal.command, methods)(timed(key, _))
        else {
          val goal = JSON.string(question, "goal").getOrElse("")
          repeated("linter_open_runs", step.goal.command, step.kind, methods, goal)(timed(key, _))
        }

      /* The per-subgoal and `simp only:` edits of Faster_Step. */
      case "suggest" =>
        val timeout = Time.ms(run_ms)
        def query(what: String, function: String, args: List[String]) =
          Pide.Question(tag + ":" + what, lemma.theory, step.goal.command, function, args, timeout)
        val split =
          step.split.map({ case (first, _) =>
            first -> query("subgoals", "linter_subgoals", first :: Faster_Step.subgoal_closers(step)) })
        val rules =
          if (step.kind == "by" && Faster_Step.uses_simp(step))
            Some(query("rules", "linter_used_rules", List(step.methods)))
          else None
        val questions = split.map(_._2).toList ::: rules.toList
        Plan.once(key, serial, questions) { answers =>
          val subgoals = split.flatMap({ case (first, q) => Faster_Step.per_subgoal(step, first, answers(q.key)) })
          val simp = rules.flatMap(q => Faster_Step.simp_only(step, answers(q.key)))
          val spent = questions.map(q => answers(q.key).long("ms").getOrElse(run_ms)).sum
          answer(key, "closes", ms = List(spent),
            suggestions = (subgoals.toList ::: simp.toList)
              .map(method => loaded.offsets.spell(step.spaced(lemma.text, method))))
        }

      case "replace" if loaded.is_definition(decl) =>
        if (get("piece", JSON.int) != 0) error("Unknown piece")
        Plan.answered(key, answer(key, "closes", suggestions = Definitions.replacements(lemma)))

      case "narrow" =>
        val call = Simp_Scope.calls(lemma).lift(get("call", JSON.int)).getOrElse(error("Unknown simp call"))
        def spaced(text: String): String =
          call match {
            case Simp_Scope.Use(step, _, _) => step.spaced(lemma.text, text)
            case _ => text
          }
        Plan(key, serial, answers =>
          Simp_Scope.narrow(lemma, call, tag, Time.ms(run_ms), answers).map(text =>
            answer(key, "closes", suggestions = List(loaded.offsets.spell(spaced(text))))))

      case _ => Plan.answered(key, answer(key, "unsupported", message = "not asked of Isabelle"))
    }
  }

  /* Serial plans run alone, after the parallel ones. */
  def answer_batch(session: Headless.Session, plans: List[Plan], progress: Progress): List[Answer] = {
    @scala.annotation.tailrec
    def settle(pending: List[(Plan, Int)], known: Pide.Answers, done: Map[Int, Answer]): Map[Int, Answer] = {
      val results = pending.map({ case (plan, i) =>
        val next =
          try plan.next(known)
          catch { case ERROR(message) => Right(answer(plan.key, "fails", message = message)) }
        (plan, i, next)
      })
      val now = done ++ results.collect({ case (_, i, Right(answer)) => i -> answer })
      val questions = results.flatMap(_._3.left.getOrElse(Nil)).filterNot(q => known.contains(q.key)).distinctBy(_.key)
      if (questions.isEmpty) now
      else {
        val open = results.collect({ case (plan, i, Left(_)) => (plan, i) })
        settle(open, known ++ Pide.ask_all(session, "xlint", questions, progress), now)
      }
    }
    val (serial, parallel) = plans.zipWithIndex.partition(_._1.serial)
    val answers = serial.foldLeft(settle(parallel, Map.empty, Map.empty))((done, plan) => settle(List(plan), Map.empty, done))
    plans.indices.toList.map(answers)
  }


  /* the protocol */

  private class Channel {
    private val out = new PrintStream(new FileOutputStream(FileDescriptor.out), false, UTF8.charset)
    private val lines = new LinkedBlockingQueue[Option[String]]
    private var pushed: Option[Option[String]] = None

    Isabelle_Thread.fork(name = "xlint_input", daemon = true) {
      val in = new java.io.BufferedReader(new java.io.InputStreamReader(System.in, UTF8.charset))
      var line = in.readLine()
      while (line != null) { lines.put(Some(line)); line = in.readLine() }
      lines.put(None)
    }

    /* The next request, or None at the end of the input; with quiet, None also if none comes in time. */
    def next(quiet: Option[Time] = None): Option[JSON.T] = {
      val line: Option[String] =
        pushed match {
          case Some(line) => pushed = None; line
          case None =>
            quiet match {
              case None => lines.take().nn
              case Some(time) =>
                lines.poll(time.ms, TimeUnit.MILLISECONDS) match {
                  case null => None
                  case None => pushed = Some(None); None
                  case line => line.nn
                }
            }
        }
      line.map(JSON.parse(_))
    }

    def push_back(request: JSON.T): Unit = pushed = Some(Some(JSON.Format(request)))

    def send(response: JSON.Object.T): Unit = out.synchronized {
      out.print(JSON.Format(response) + "\n")
      out.flush()
    }

    def error(message: String): Unit = send(JSON.Object("response" -> "error", "message" -> message))
  }

  /* xlint sends a batch's questions one after another, so a pause ends the batch. */
  private val batch_pause = Time.ms(50)

  def hello: JSON.Object.T =
    JSON.Object("response" -> "hello", "hello" ->
      JSON.Object("prover" -> "isabelle", "version" -> Isabelle_System.getenv("ISABELLE_IDENTIFIER"),
        "native_lints" -> List(Unused_Imports.name), "closers" -> Faster_Step.methods))

  def serve(options: Options, dirs: List[Path], session_name: Option[String], logic: String,
      progress: Progress): Unit = {
    val channel = new Channel
    var done = false
    while (!done) {
      channel.next() match {
        case None => done = true
        case Some(request) =>
          JSON.string(request, "request") match {
            case Some("hello") => channel.send(hello)
            case Some("load") =>
              try {
                val file = Path.explode(JSON.string(request, "file").getOrElse(error("Load without file")))
                load(options, dirs, session_name, logic, file.absolute, progress) { theories =>
                  val loaded = theories.read(file.absolute)
                  channel.send(loaded.response(options))
                  answer_questions(channel, theories, Some(loaded), options, dirs, progress)
                }
                done = true
              }
              catch { case ERROR(message) => channel.error(message) }
            case Some("load_session") =>
              try {
                val name = JSON.string(request, "session").getOrElse(error("Load without session"))
                load_session(options, dirs, name, progress) { theories =>
                  channel.send(JSON.Object("response" -> "session", "files" -> theories.names.map(_.path.absolute.implode)))
                  answer_questions(channel, theories, None, options, dirs, progress)
                }
                done = true
              }
              catch { case ERROR(message) => channel.error(message) }
            case _ => channel.error("Load a file first")
          }
      }
    }
  }

  /* Answer questions about the file loaded last until the input ends. */
  private def answer_questions(channel: Channel, theories: Theories, first: Option[Loaded],
      options: Options, dirs: List[Path], progress: Progress): Unit = {
    var current = first
    def loaded: Loaded = current.getOrElse(error("Load a file first"))
    var done = false
    while (!done) {
      channel.next() match {
        case None => done = true
        case Some(request) =>
          JSON.string(request, "request") match {
            case Some("hello") => channel.send(hello)
            case Some("load") =>
              try {
                current = None
                val file = Path.explode(JSON.string(request, "file").getOrElse(error("Load without file")))
                current = Some(theories.read(file.absolute))
                channel.send(loaded.response(options))
              }
              catch { case ERROR(message) => channel.error(message) }
            case Some("lint") =>
              try {
                val findings = theories.unused_imports(loaded, request, first.isEmpty)
                channel.send(JSON.Object("response" -> "findings", "findings" -> findings))
              }
              catch { case ERROR(message) => channel.error(message) }
            case Some("ask") =>
              val batch = new scala.collection.mutable.ListBuffer[JSON.T]
              var next: Option[JSON.T] = Some(request)
              while (next.isDefined) {
                val ask = next.get
                if (JSON.string(ask, "request").contains("ask")) {
                  batch += JSON.value(ask, "question").getOrElse(JSON.Object.empty)
                  next = channel.next(Some(batch_pause))
                }
                else { channel.push_back(ask); next = None }
              }
              val plans = batch.toList.zipWithIndex.map((question, i) =>
                try plan(loaded, question, i.toString, options)
                catch {
                  case ERROR(message) =>
                    val key = JSON.string(question, "key").getOrElse("")
                    Plan.answered(key, answer(key, "fails", message = message))
                })
              progress.echo("xlint_server: " + plans.length + " questions at once", verbose = true)
              for (answer <- answer_batch(theories.session, plans, progress))
                channel.send(JSON.Object("response" -> "answer", "answer" -> answer))
            case _ => channel.error("This server has loaded its theories")
          }
      }
    }
  }

  /* The checked theories that a client can load. The owner is their session, if they have one. */
  final class Theories(val session: Headless.Session, options: Options, dirs: List[Path], structure: Sessions.Structure,
      owner: Option[(String, Sessions.Deps)], result: Headless.Use_Theories_Result,
      val names: List[Document.Node.Name], progress: Progress) {
    /* Taken before any question, as PIDE prunes the checked version after that. */
    private val state = session.get_state()

    private lazy val expected: Set[String] =
      result.nodes.flatMap({ case (name, _) =>
        Diagnostic_Commands.expecting(Cmd.read(result.snapshot(name).node)) }).toSet

    def read(file: Path): Loaded = {
      val name =
        names.find(_.path.canonical_file == file.canonical_file).getOrElse(error("Theory not loaded: " + file))
      val snapshot = result.snapshot(name)
      val offsets = new Offsets(File.read(file))
      if (offsets.text != snapshot.node.source) error("The theory's text is not the file's: " + file)

      val lemmas = Lemma.read(state, snapshot)
      progress.echo(lemmas.count(_.ok).toString + " of " + lemmas.length + " lemmas check")
      /* The later theories are only known with a session. */
      val definitions =
        if (owner.isEmpty) Nil
        else Lemma.definitions(state, snapshot, downstream(name, offsets.text)).filter(_.ok)
      def key(lemma: Lemma): String = file.implode + ":" + offsets.byte(lemma.start)
      val decls = (lemmas ::: definitions).map(lemma => key(lemma) -> lemma).toMap
      new Loaded(offsets, decls, definitions.map(key).toSet, snapshot, expected)
    }

    private lazy val later_sessions: List[String] =
      owner.toList.flatMap({ case (s, deps) =>
        Downstream.session_texts(structure, s, deps(s).proper_session_theories.map(_.path)) })

    /* The texts that may use what the theory defines. */
    private def downstream(name: Document.Node.Name, text: String): Downstream =
      new Downstream(() => Downstream.formal(text), () =>
        owner.toList.flatMap { case (s, deps) =>
          val own = deps(s).proper_session_theories
          val imports = own.map(n => n -> deps(s).known_theories(n.theory).imports.map(_._1)).toMap
          Downstream.importers(imports, name).map(n => Downstream.formal(Symbol.encode(File.read(n.path)))) :::
            later_sessions
        })

    /* Keeps a failure, so that it is not repeated for every theory. */
    private var all_imports: Option[Exn.Result[Map[String, Unused_Imports.Fix]]] = None

    private def check_imports(options: Options, only: Option[String]): Map[String, Unused_Imports.Fix] =
      owner.fold(Map.empty)({ case (s, _) => exclusive(Unused_Imports.check(options, s, dirs, progress, only)) })

    /* Builds a copy of the session, once for all its theories if xlint lints the whole session. */
    def unused_imports(loaded: Loaded, request: JSON.T, whole: Boolean): List[JSON.T] = {
      val lint = JSON.string(request, "name").getOrElse(error("Missing lint name"))
      if (lint != Unused_Imports.name) error("Unknown lint " + lint)
      val name = loaded.snapshot.node_name
      val opts = options + ("linter_timeout=" + JSON.long(request, "timeout_ms").getOrElse(30000L) / 1000.0)
      val fixes =
        if (whole) {
          if (all_imports.isEmpty) all_imports = Some(Exn.capture(check_imports(opts, None)))
          Exn.release(all_imports.get)
        }
        else if (loaded.snapshot.node.thy.imports.length < 2) Map.empty
        else check_imports(opts, Some(name.theory))
      fixes.get(name.theory).toList.map(fix =>
        JSON.Object("lint" -> lint, "decl" -> name.theory, "line" -> fix.found.line, "message" -> fix.found.message,
          "edits" -> fix.deletions.map(range =>
            JSON.Object("range" -> loaded.offsets.range(range), "text" -> ""))))
    }

    /* Patched sessions share heap names across concurrent servers. */
    private def exclusive[A](body: => A): A =
      using(new java.io.RandomAccessFile(Path.explode("$ISABELLE_HOME_USER/xlint-imports.lock").file, "rw")) { handle =>
        using(handle.getChannel.nn.lock().nn)(_ => body)
      }
  }

  /* Check the file in a session that has it among its theories, else on logic. */
  def load(options: Options, dirs: List[Path], session_name: Option[String], logic: String, file: Path,
      progress: Progress)(body: Theories => Unit): Unit = {
    if (!file.is_file) error("No file " + file)
    val structure = Sessions.load_structure(options, dirs = dirs)
    val found =
      session_name match {
        case Some(name) =>
          val deps = Sessions.deps(structure.selection(name), progress = progress)
          val theory = deps(name).proper_session_theories.find(_.path.canonical_file == file.canonical_file)
          Some((name, theory.getOrElse(error("Session " + quote(name) + " has no theory " + file)), deps))
        case None => session_of(options, structure, file, progress)
      }
    val (parent, include, theory, master_dir) =
      found match {
        case Some((name, theory, deps)) =>
          progress.echo("Theory " + theory.theory + " of session " + name)
          (structure(name).parent.getOrElse("Pure"), deps.sessions_structure.imports_topological_order,
            theory.theory, "")
        case None =>
          progress.echo("No session has " + file + ", so it goes on " + logic)
          (logic, Nil, file.drop_ext.base.implode, file.dir.implode)
      }

    Pide.session(options, structure, parent, dirs, include, progress) { (session, _) =>
      val result = Pide.use_theories(session, file.implode, List(theory), progress, master_dir = master_dir)
      val names = result.nodes.map(_._1).filter(_.path.canonical_file == file.canonical_file)
      body(new Theories(session, options, dirs, structure, found.map(f => (f._1, f._3)), result, names, progress))
    }
  }

  def load_session(options: Options, dirs: List[Path], name: String, progress: Progress)
      (body: Theories => Unit): Unit = {
    val structure = Sessions.load_structure(options, dirs = dirs)
    val deps = Sessions.deps(structure.selection(name), progress = progress)
    val own = deps(name).proper_session_theories.map(_.theory)
    val parent = structure(name).parent.getOrElse("Pure")
    val include = deps.sessions_structure.imports_topological_order

    Pide.session(options, structure, parent, dirs, include, progress) { (session, _) =>
      val result = Pide.use_theories(session, name, own, progress)
      val names = result.nodes.map(_._1).filter(node => own.contains(node.theory))
      body(new Theories(session, options, dirs, structure, Some((name, deps)), result, names, progress))
    }
  }


  /* Isabelle tool wrapper */

  val isabelle_tool =
    Isabelle_Tool("xlint_server", "answer xlint's questions about a theory (JSON lines)",
      Scala_Project.here,
      { args =>
        val dirs = new scala.collection.mutable.ListBuffer[Path]
        var session_name: Option[String] = None
        var logic = "HOL"
        var options = Options.init()
        var verbose = false

        val getopts = Getopts("""
Usage: isabelle xlint_server [OPTIONS]

  Options are:
    -d DIR       include session directory
    -l LOGIC     logic of a theory that no session has (default: """ + quote(logic) + """)
    -o OPTION    override Isabelle system OPTION (via NAME=VAL or NAME)
    -s SESSION   the session of the theory (default: the session in a -d directory
                 that has it)
    -v           verbose: say how many questions go to the prover at once

  Speak xlint's protocol on stdin and stdout: check the theory that xlint loads in a
  headless PIDE session, then answer its questions about single lemmas, e.g.

    xlint -s "isabelle xlint_server -d DIR" FILE.thy
    xlint -s "isabelle xlint_server -d DIR" -S SESSION
""",
          "d:" -> (arg => dirs += Path.explode(arg)),
          "l:" -> (arg => logic = arg),
          "o:" -> (arg => options = options + arg),
          "s:" -> (arg => session_name = Some(arg)),
          "v" -> (_ => verbose = true))

        if (getopts(args).nonEmpty) getopts.usage()

        /* stdout is the protocol's; everything else goes to stderr. */
        System.setOut(System.err)
        Console.withOut(System.err.nn) {
          serve(options, dirs.toList, session_name, logic, new Console_Progress(verbose = verbose, stderr = true))
        }
      })
}
