theory Def_Lints_Code
  imports Main
begin

text \<open>What definitions should find, in a theory that evaluates its datatype.\<close>

(* definitions: `(plugins del: extraction lifting "quickcheck" size transfer)`; code stays *)
datatype digit = Zero | One | Two

value "[Zero, One, Two]"

end
