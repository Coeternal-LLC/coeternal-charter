import Lake
open Lake DSL
package CoeternalCharter
require Legislation from git "https://github.com/Coeternal-LLC/law-dsl.git" @ "d799ba9498ff4c42e8e1136649920b1c38545df4"
require verso from git "https://github.com/leanprover/verso.git" @ "v4.36.0"
@[default_target] lean_lib Charter
@[default_target] lean_exe charter where
  root := `Charter.Main
