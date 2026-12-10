import Lake
open Lake DSL
package CoeternalCharter
require Legislation from git "https://github.com/Coeternal-LLC/law-dsl.git" @ "4b6065653a1696fe6eba397c48fbc2adb394eaf1"
require verso from git "https://github.com/leanprover/verso.git" @ "v4.36.0"
@[default_target] lean_lib Charter where
  globs := #[.andSubmodules `Charter]
@[default_target] lean_exe charter where
  root := `Charter.Main
