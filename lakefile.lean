import Lake
open Lake DSL
package CoeternalCharter
require Legislation from git "https://github.com/Coeternal-LLC/law-dsl.git" @ "88f327c810be15cff5400b62b0f524a0ae15679d"
require verso from git "https://github.com/leanprover/verso.git" @ "v4.36.0"
@[default_target] lean_lib Charter where
  globs := #[.andSubmodules `Charter]
@[default_target] lean_exe charter where
  root := `Charter.Main
