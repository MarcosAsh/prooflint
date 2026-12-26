/* Line numbers of offsets in a theory's text. */

package isabelle.isabelle_linter

import isabelle._


/* Line.Document drops the \r of \r\n, so its offsets are not the text's. */
sealed case class Lines(text: String) {
  private lazy val breaks: Array[Int] = text.indices.filter(text(_) == '\n').toArray

  /* Counted from 1. */
  def line(offset: Text.Offset): Int = {
    val i = java.util.Arrays.binarySearch(breaks, offset)
    (if (i < 0) - i - 1 else i) + 1
  }
}
