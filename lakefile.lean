import Lake
open Lake DSL
package CoeternalCharter
require Legislation from git "https://github.com/Coeternal-LLC/law-dsl.git" @ "42f9188d2c5869fb1e778176043206e18b7f95dc"
require verso from git "https://github.com/leanprover/verso.git" @ "v4.36.0"
@[default_target] lean_lib Charter
@[default_target] lean_exe charter where
  root := `Charter.Main
