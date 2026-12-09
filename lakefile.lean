import Lake
open Lake DSL
package CoeternalCharter
require Legislation from git "https://github.com/Coeternal-LLC/law-dsl.git" @ "5aae680926a952cc6d659f1ee9d6eef966d9af50"
require verso from git "https://github.com/leanprover/verso.git" @ "v4.36.0"
@[default_target] lean_lib Charter
@[default_target] lean_exe charter where
  root := `Charter.Main
