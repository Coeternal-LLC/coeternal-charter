import Lake
open Lake DSL
package CoeternalCharter
require Legislation from git "https://github.com/Coeternal-LLC/law-dsl.git" @ "5163b8cef876f0af5994b87d0efd97c400c2f674"
require verso from git "https://github.com/leanprover/verso.git" @ "v4.36.0"
@[default_target] lean_lib Charter where
  globs := #[.andSubmodules `Charter]
@[default_target] lean_exe charter where
  root := `Charter.Main
