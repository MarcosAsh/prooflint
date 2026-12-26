/* What a parent costs over a repository's past commits: a heap has to be built, and built again
   whenever one of its theories changes. */

package isabelle.isabelle_linter

import isabelle._

import java.io.{File => JFile}


object History {
  /* Seconds to wait for the added heaps once, then to keep the session built for a year. */
  sealed case class Cost(first: Double, yearly: Double, rebuilds: Int) {
    def total: Double = first + yearly
  }

  /* A session the new parent brings in, with every theory file its heap depends on. */
  sealed case class Added(seconds: Double, files: Set[String])

  /* Median time of an AFP build beyond the session's own, without and with storing a heap. */
  val start_seconds = 2.0
  val heap_seconds = 10.4

  private val year = 365.25 * 24 * 3600


  /* The last years of history up to the latest commit, for git or Mercurial. */
  def read(dir: Path, years: Double): History = {
    def run(script: String): Process_Result = Isabelle_System.bash(script, cwd = dir.expand)

    /* The nearest repository, as one can hold a checkout of another. */
    val nearest =
      Iterator.iterate(dir.canonical_file: JFile | Null)(d => if (d == null) null else d.getParentFile)
        .takeWhile(_ != null).map(_.nn).find(d => new JFile(d, ".git").exists || new JFile(d, ".hg").exists)
    val git = !nearest.exists(d => !new JFile(d, ".git").exists)
    val root = run(if (git) "git rev-parse --show-toplevel" else "hg root")
    if (!root.ok) error("Neither a git nor a Mercurial repository: " + dir)

    val log =
      if (git) {
        run("git log -1 --format=@%ct && git -c core.quotePath=false log --reverse --no-merges --no-renames --format=@%ct --name-only -- ':(top)*.thy'")
      }
      else run("hg log -r . -T '@{date|hgdate}\\n' && hg log -r '::. and not merge()' -T '@{date|hgdate}\\n{files % \"{file}\\n\"}'")

    val top = new JFile(root.check.out).getCanonicalFile.nn
    val commits = parse(log.check.out_lines)
      .map({ case (time, files) => time -> files.map(file => new JFile(top, file).getPath.nn) })
    val start = commits.headOption.map(_._1).getOrElse(0L) - years * year
    History(for ((time, files) <- commits if time >= start && files.nonEmpty) yield files, years)
  }

  /* Lines of `@SECONDS`, each followed by the files of that commit. */
  def parse(lines: List[String]): List[(Long, Set[String])] =
    lines.foldLeft(List.empty[(Long, Set[String])]) {
      case (commits, line) if line.matches("@\\d+( -?\\d+)?") =>
        (Value.Long.parse(line.drop(1).takeWhile(_ != ' ')), Set.empty[String]) :: commits
      case ((time, files) :: rest, line) if line.endsWith(".thy") => (time, files + line) :: rest
      case (commits, _) => commits
    }.reverse
}

sealed case class History(commits: List[Set[String]], years: Double) {
  private val changed = commits.flatten.toSet

  /* Rebuild the session after every commit that touches it or a parent. */
  def cost(seconds: Double, files: Set[String], added: List[History.Added]): History.Cost = {
    val first = added.map(_.seconds).sum
    val needed = files.intersect(changed)
    val heaps = added.map(heap => heap.seconds -> heap.files.intersect(changed))

    var built = false
    var rebuilds = 0
    var spent = 0.0
    for (commit <- commits) {
      val stale = heaps.filter(_._2.exists(commit))
      if (stale.nonEmpty || needed.exists(commit)) {
        rebuilds += 1
        spent += seconds
        /* The first build of the heaps is counted on its own. */
        if (built) spent += stale.map(_._1).sum
        built = true
      }
    }
    History.Cost(first, spent / years, rebuilds)
  }
}
