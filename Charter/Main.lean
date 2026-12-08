import Charter.Checks
import Charter.Docket
open Charter Charter.Fixtures Legislation
def main (args : List String) : IO Unit := do
  if args == ["renewal"] then
    let describe := fun (value : Option Bool) => match value with
      | some true => "yes" | some false => "no" | none => "unresolved"
    let rows := Renewal.Example.docs
    IO.println ("Word holds the mandate at minute 12? " ++ describe
      (Renewal.Example.atView rows .reviewer 12 (Renewal.mandate Renewal.Example.renewal)))
    for (name, t) in [("AAF credential", Renewal.Example.aaf), ("Signed letter", Renewal.Example.letter)] do
      IO.println name
      IO.println ("  Evidence verified by the vendor at minute 12? " ++ describe
        (Renewal.Example.atView rows .registrar 12 (Renewal.presented t)))
      IO.println ("  Reliance established without an applicable clause? " ++ describe (Renewal.Example.binds rows t))
      IO.println ("  Reliance established under the example clause? " ++ describe
        (Renewal.Example.binds (Renewal.Example.agreement :: rows) t))
    IO.println ("Directory may disclose under order 51 at minute 18? " ++ describe
      (Renewal.Example.atView rows .registry 18 (Renewal.identify Renewal.Example.request)))
    return
  if args == ["gaps"] then
    for i in issues do IO.println i.text
    return
  for (title, condition, rows) in [
    ("Spirit appoints a successor", (management .launch .spirit (motion _)).condition, spiritRows),
    ("Creator has adopted but only Spirit is named in the resolution",
      (management .launch .creator (motion _)).condition, basis .creator ++ spiritRows),
    ("One document names both companies", (management .launch .creator (motion _)).condition, creatorRows ++ spiritRows),
    ("Word receives service for Spirit", (necessaryTask .spirit .service 4).condition, serviceRows),
    ("Manager A binds Spirit in the ordinary course", (managerBinds .spirit "A" 3).condition, managerRows),
    ("Trust payment to Word", (payWord "A" 25).condition, trustRows)] do
    let outcome := match condition.eval (records rows) view with
      | some true => "established"
      | some false => "condition false"
      | none => "unresolved"
    IO.println (title ++ " — " ++ outcome)
    IO.println (condition.explain (records rows) view)
