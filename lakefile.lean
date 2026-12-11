import Lake
open Lake DSL
package CoeternalCharter
require Legislation from git "https://github.com/Coeternal-LLC/law-dsl.git" @ "77a68a92f78531585fb20343b750dbcc4c22a0d6"
require verso from git "https://github.com/leanprover/verso.git" @ "v4.36.0"
@[default_target] lean_lib Charter where
  globs := #[.andSubmodules `Charter]
@[default_target] lean_exe charter where
  root := `Charter.Main
