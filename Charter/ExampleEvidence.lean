import Charter.Terms

namespace Charter.Fixtures
open Legislation

def view : View Unit := ⟨(), ⟨20⟩, ⟨20⟩⟩
-- Only evidence terms are admissible here. A named conclusion is a Formula, not a Q.
def observation (q : Q) (value : (Q.ty q).Value) (doc : String) : Entry Q Unit :=
  attest none q ⟨rfl, value, doc, ⟨10⟩, ⟨10⟩, none, ()⟩
def adopted (i : Instrument) := observation (.instrument i .executedText) true "illustrative executed instrument"
def handover := observation (.handover .signedTransferDelivered) true "illustrative transfer"
def basis (c : Principal) := [adopted (.agreement c .launch), adopted (.recognition c), adopted .directorCharter, handover]

end Charter.Fixtures
