import Charter.RenewalChecks
import Charter
namespace Charter.Fixtures
open Legislation

def view : View Unit := ⟨(), ⟨20⟩, ⟨20⟩⟩
-- Only evidence terms are admissible here. A named conclusion is a Formula, not a Q.
def observation (q : Q) (value : (Q.ty q).Value) (doc : String) : Entry Q Unit :=
  attest none q ⟨rfl, value, doc, ⟨10⟩, ⟨10⟩, none, ()⟩
def adopted (i : Instrument) := observation (.instrument i .executedText) true "illustrative executed instrument"
def handover := observation (.handover .signedTransferDelivered) true "illustrative transfer"
def motion (c : Principal) : Motion c := ⟨17, .appointSuccessor "candidate A"⟩
def decision (c : Principal) := observation (.decision c (motion c) .directorResolved) true "joint resolution 17"
def signature (c : Principal) := observation (.signature c (motion c) .officeSignedRecord) true "joint resolution 17"
def basis (c : Principal) := [adopted (.agreement c .launch), adopted (.recognition c), adopted .directorCharter, handover]
def supported (rows : List (Entry Q Unit)) (n : Norm) :=
  (n.apply? (records rows) view).isSome

#guard (management .current .creator ⟨2,.bind⟩).consequence == .exercise .rachel .creator ⟨2,.bind⟩
#guard supported [adopted (.agreement .creator .current)] (management .current .creator ⟨2,.bind⟩)
#guard !supported [adopted (.agreement .creator .current)] (management .current .creator (motion _))

def spiritRows := basis .spirit ++ [signature .spirit, decision .spirit]
def creatorRows := basis .creator ++ [signature .creator, decision .creator]
#guard supported spiritRows (management .launch .spirit (motion _))
#guard !supported (basis .creator ++ spiritRows) (management .launch .creator (motion _))
#guard supported (creatorRows ++ spiritRows) (management .launch .creator (motion _))
#guard !supported spiritRows (management .launch .spirit ⟨18, .appointSuccessor "candidate A"⟩)
#guard !supported spiritRows (management .launch .spirit ⟨17, .appointSuccessor "candidate B"⟩)
def service : Motion .spirit := ⟨4,.delegate .service⟩
def serviceRows := basis .spirit ++ [adopted .agency,
  observation (.decision .spirit service .directorResolved) true "service resolution",
  observation (.signature .spirit service .officeSignedRecord) true "service resolution"]
#guard !supported serviceRows (necessaryTask .spirit .service 4)

def changeRows := basis .spirit ++ [adopted .agency,
  observation (.approval (.code "a") .signedApproval) true "signed approval for a",
  observation (.delay .windowLength) 5 "illustrative agreement schedule",
  observation (.publication (.code "b") .publishedAt) 15 "publication for b"]
#guard (clearedChange (.code "a")).eval (records changeRows) view == none
#guard (clearedChange (.code "a")).eval (records (observation (.publication (.code "a") .publishedAt)
  15 "publication for a" :: changeRows)) view == some true
#guard (clearedChange (.code "a")).eval (records (observation (.publication (.code "a") .publishedAt)
  16 "later publication for a" :: changeRows)) view == some false
def trustRows := [adopted .trust, observation (.incumbency "A" .wordManager) true "manager register"]
#guard supported trustRows (trustee "A")
#guard !supported trustRows (trustee "B")
#guard !supported trustRows (payWord "A" 25)
def courtRows := [adopted .haltProtocol, observation (.order 12 "R" .haltAndDeliver) true "order 12",
  observation (.access 12 1 "R" "record A" .recordRequested) true "request 1"]
#guard supported courtRows (privateRecord 12 1 "R" "record A")
#guard !supported courtRows (privateRecord 12 1 "R" "record B")
#guard !supported courtRows (release 12 "R")
def unpaid := records [observation (.sale 4 .orderFailed) true "failed order 4"]
#guard (duty (.refund 4)).condition.eval unpaid view == some true
#guard (duty (.refund 5)).condition.eval unpaid view == none
def outstanding : DutyHistory unpaid view [] [.refund 4] :=
  .incur (.unchanged []) _ (by unfold Established; native_decide)
example : ¬ Established unpaid view (.read (Q.performance (.refund 4) .performed)) := by unfold Established; native_decide
#guard (overflowTriggered 8).eval (records [observation (.treasurySnapshot 8 .usdCents) 1000000 "balance"]) view == some false
#guard (overflowTriggered 8).eval (records [observation (.treasurySnapshot 8 .usdCents) 1000001 "balance"]) view == some true
#guard (distributableOverflow 8).eval (records [observation (.treasurySnapshot 8 .usdCents) 1000001 "balance"]) view == none
end Charter.Fixtures

namespace Charter.Fixtures
open Legislation
#guard !supported serviceRows (management .launch .spirit service)
#guard supported [adopted .wordAgreement] bindWord
#guard !supported [adopted .wordAgreement] einParty
#guard supported [observation (.publicAct 9 .spirit .decreeEntered) true "decree"] (judicialDecree 9 .spirit)
#guard !supported [observation (.publicAct 9 .spirit .decreeEntered) true "decree"] (judicialDecree 9 .creator)
#guard !supported [observation (.publicAct 9 .spirit .decreeEntered) true "decree"] (cancellation 9 .spirit)
#guard (overflowCents 8).eval (records [observation (.treasurySnapshot 8 .usdCents) 1000001 "balance"]) view == some 1
#guard (overflowCents 8).eval (records [observation (.treasurySnapshot 8 .usdCents) 950000 "balance"]) view == some 0
#guard scheduledOwner .treasury == none
#guard scheduledOwner (.orderAddress 8) == some (.entity .spirit)
#guard issues.all (fun i => i.unresolved.eval (records []) view == none)
end Charter.Fixtures
