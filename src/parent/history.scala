/* What a parent costs over a repository's past commits: a heap has to be built, and built again
   whenever one of its theories changes. */

package isabelle.isabelle_linter

import isabelle._

import java.io.{File => JFile}


object History {
  /* Seconds to build the added heaps once, then to keep the session built for a year. */
  sealed case class Cost(first: Double, yearly: Double, rebuilds: Int) {
    def total: Double = first + yearly
  }

  /* A session the new parent brings in, with every theory file its heap depends on. */
  sealed case class Added(seconds: Double, files: Set[String])

  private val year = 365.25 * 24 * 3600


  /* The last years of history up to the latest commit, for git or Mercurial. */
  def read(dir: Path, years: Double): History = {
    def run(script: String): Process_Result = Isabelle_System.bash(script, cwd = dir.expand)

    val git = run("git rev-parse --show-toplevel")
    val root = if (git.ok) git else run("hg root")
    if (!root.ok) error("Neither a git nor a Mercurial repository: " + dir)

    val log =
      if (git.ok) {
        run("git -c core.quotePath=false log --reverse --no-merges --no-renames --format=@%ct --name-only -- ':(top)*.thy'")
      }
      else run("hg log -r '::. and not merge()' -T '@{date|hgdate}\\n{files % \"{file}\\n\"}'")

    val top = new JFile(root.check.out).getCanonicalFile.nn
    val commits = parse(log.check.out_lines)
      .map({ case (time, files) => time -> files.map(file => new JFile(top, file).getPath.nn) })
    val start = commits.map(_._1).maxOption.getOrElse(0L) - years * year
    History(for ((time, files) <- commits if time >= start) yield files, years)
  }

  /* Lines of `@SECONDS`, each followed by the files of that commit. */
  def parse(lines: List[String]): List[(Long, Set[String])] =
    lines.foldLeft(List.empty[(Long, Set[String])]) {
      case (commits, line) if line.startsWith("@") =>
        (Value.Long.parse(line.drop(1).takeWhile(_ != ' ')), Set.empty[String]) :: commits
      case ((time, files) :: rest, line) if line.endsWith(".thy") => (time, files + line) :: rest
      case (commits, _) => commits
    }.reverse.filter(_._2.nonEmpty)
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
