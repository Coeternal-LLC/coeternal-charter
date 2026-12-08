import Lake
open Lake DSL
package CoeternalCharter
require Legislation from git "https://github.com/Coeternal-LLC/law-dsl.git" @ "3502b28deff66122c9a95315a330e083f8fbb75d"
@[default_target] lean_lib Charter
@[default_target] lean_exe charter where
  root := `Charter.Main
  moreLinkArgs := if System.Platform.isOSX then #["-Wl,-no_data_const"] else #[]
