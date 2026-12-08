import Lake
open Lake DSL
package CoeternalCharter
require Legislation from git "https://github.com/Coeternal-LLC/law-dsl.git" @ "b3abaee45d76f5871b66061d8d35b9aea2df00aa"
require verso from git "https://github.com/leanprover/verso.git" @ "v4.36.0"
@[default_target] lean_lib Charter
@[default_target] lean_exe charter where
  root := `Charter.Main
