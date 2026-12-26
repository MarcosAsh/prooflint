/* The Isabelle tools of this component. */

package isabelle.isabelle_linter

import isabelle._


class Tools extends Isabelle_Scala_Tools(Xlint_Server.isabelle_tool, Collect.collect_tool, Census.census_tool,
  Retime.retime_tool, Parent.parent_tool)
