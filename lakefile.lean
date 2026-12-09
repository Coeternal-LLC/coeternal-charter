import Lake
open Lake DSL
package CoeternalCharter
require Legislation from git "https://github.com/Coeternal-LLC/law-dsl.git" @ "c8dd8f194e0a43767e09a5c24dc860ba9ca6ee54"
require verso from git "https://github.com/leanprover/verso.git" @ "v4.36.0"
@[default_target] lean_lib Charter
@[default_target] lean_exe charter where
  root := `Charter.Main
