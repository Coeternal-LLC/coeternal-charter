import Charter.Renewal

namespace Charter.Renewal.Example
open Legislation

def renewal : Renewal := ⟨.operating, "charter.example", 17⟩
def credential : Credential := ⟨.registry, 23⟩
def aaf : Transaction := ⟨renewal, .registrar, .credential 23 91, ⟨12⟩, ⟨8⟩⟩
def letter : Transaction := { aaf with medium := .letter 42 }
def proof : Presentation := ⟨credential, .registrar, renewal, 91⟩
def request : Request := ⟨credential, .operating, 51, .reviewer⟩
abbrev Row := Entry Input Party
def receipt (audience : Option Party) (atMinute : Nat) (q : Input)
    (value : (Input.ty q).Value) (ref : String) : Row :=
  attest audience q ⟨rfl,value,ref,⟨atMinute⟩,⟨atMinute⟩,none,()⟩

def statement (t : Transaction) : Statement := ⟨.company .operating,.principal,t.medium,.agentCompanyMayRenew t.renewal⟩
def relianceRecord (t : Transaction) :=
  receipt (some .reviewer) 12 (.conduct t .completedInReliance) true "vendor receipt for completed renewal"
def agreement := receipt none 1 (.instrument .operating .relianceClauseEffective) true "fictional reliance agreement"

def docs : List Row := [
  receipt (some .reviewer) 1 (.grant renewal .agentCompanyDesignated) true "Operating Company's signed designation",
  receipt (some .reviewer) 1 (.mandateEnd renewal .effectiveMinute) 30 "original expiry",
  receipt (some .reviewer) 10 (.mandateEnd renewal .effectiveMinute) 10 "signed immediate withdrawal",
  receipt none 1 (.policy .registry .statusMaximumAge) 6 "directory practice",
  receipt none 8 (.snapshotDate credential .asOf) 8 "status bulletin 8",
  receipt none 8 (.snapshot credential ⟨8⟩ .registrationActive) true "bulletin 8, registration",
  receipt none 8 (.snapshot credential ⟨8⟩ .authorityClaimActive) true "bulletin 8, claim",
  receipt none 1 (.validity credential .expires) 30 "credential expiry",
  receipt (some .registrar) 12 (.status proof .signatureVerified) true "verifier, ID signature",
  receipt (some .registrar) 12 (.status proof .holderProofVerified) true "verifier, challenge 91",
  receipt (some .registrar) 8 (.assertion (statement aaf) .uttered) true "signed authorization in presentation",
  receipt (some .registrar) 8 (.assertion (statement letter) .uttered) true "signed authorization in letter",
  receipt (some .registrar) 12 (.letter letter .signatureVerified) true "verifier, letter 42",
  relianceRecord aaf, relianceRecord letter,
  receipt none 14 (.snapshotDate credential .asOf) 14 "status bulletin 14",
  receipt none 14 (.snapshot credential ⟨14⟩ .registrationActive) true "registration continues",
  receipt none 14 (.snapshot credential ⟨14⟩ .authorityClaimActive) false "authority claim revoked",
  receipt none 1 (.process .registry .courtOrderProcessPublished) true "published court-order policy",
  receipt (some .registry) 1 (.escrow request .principalMappingRetained) true "retained directory mapping",
  receipt (some .registry) 17 (.disclosure request .orderIssued) true "court order for case 51"]

def atView (rows : List Row) (who : Party) (minute : Nat) (f : Condition) :=
  f.eval (records rows) ⟨who,⟨minute⟩,⟨minute⟩⟩
def binds (rows : List Row) (t : Transaction) :=
  bindsThroughReliance.assess (records rows) .reviewer ⟨20⟩ t

#guard atView docs .reviewer 9 (mandate renewal) == some true
#guard atView docs .reviewer 12 (mandate renewal) == some false
#guard atView docs .registrar 12 (presented aaf) == some true
#guard atView docs .registrar 12 (presented letter) == some true
#guard binds docs aaf == none
#guard binds docs letter == none
#guard binds (agreement :: docs) aaf == some true
#guard binds (agreement :: docs) letter == some true
#guard (bindsThroughReliance.apply? (records (agreement :: docs)) .reviewer ⟨20⟩ aaf).isSome
#guard bindsThroughReliance.assess (records (agreement :: docs)) .reviewer ⟨11⟩ aaf == none
#guard atView docs .registrar 14 (presented aaf) == some false
#guard atView docs .registrar 14 (AAF.verifies (verification ⟨14⟩) proof) == some false
#guard atView docs .registrar 12 (presented { aaf with renewal.company := .holding }) == none
#guard atView docs .registrar 12 (presented { aaf with medium := .credential 23 92 }) == none
#guard atView docs .reviewer 12 (presented aaf) == none
#guard atView docs .registry 16 (identify request) == none
#guard atView docs .registry 18 (identify request) == some true
#guard atView docs .registrar 18 (identify request) == none
#guard atView docs .registry 18 (identify { request with principal := .holding }) == none
#guard atView docs .registry 18 (identify { request with caseNumber := 52 }) == none

-- Administrative Agent's statement keeps its issuer even when its content and occasion match.
def agentCompanySays : Statement := { statement aaf with speaker := .agentCompany, capacity := .agent }
def contrary : Statement := { agentCompanySays with content := .agentCompanyMayNotRenew renewal }
def agentCompanyOnly := [receipt (some .registrar) 8 (.assertion agentCompanySays .uttered) true "Administrative Agent's own statement"]
#guard atView agentCompanyOnly .registrar 12 (says agentCompanySays) == some true
#guard atView agentCompanyOnly .registrar 12 (asserted aaf) == none
#guard atView agentCompanyOnly .registrar 12 (says contrary) == none
#guard atView agentCompanyOnly .registrar 12 (mandate renewal) == none
def instructions := [receipt none 1 (.registrationClause .operating .memberMayRegisterOffice) true "proposed enrollment clause",
  receipt none 2 (.enrollment .operating credential .memberInstructed) true "member instruction"]
#guard atView instructions .registry 3 (enrollmentInstruction .operating credential .memberInstructed) == some true
#guard atView instructions .registry 3 (enrollmentInstruction .holding credential .memberInstructed) == none
#guard atView instructions .registry 3 (enrollmentInstruction .operating credential .memberWithdrew) == none
def reg : Registration := ⟨.registry, 7, .operating, .memberProcedure⟩
def registrationRows := instructions ++ [
  receipt (some .registry) 1 (.proofing .registry .operating .entityProofed) true "entity proofing record",
  receipt (some .registry) 2 (.registrationInstruction reg .memberRequestAuthenticated) true "authenticated request"]
#guard atView registrationRows .registry 3 (mayRegister reg) == some true
#guard atView registrationRows .registry 3 (mayRegister { reg with principal := .holding }) == none
-- The original bulletin ages out even if a later bulletin is unavailable.
def originalBulletin := docs.filter (fun row => row.receipt.recorded.minute < 14)
#guard atView originalBulletin .registrar 13 (presented aaf) == some true
#guard atView originalBulletin .registrar 14 (presented aaf) == some false
-- A late admission of the letter cannot change what the vendor saw at minute 12.
def lateLetter := docs.filter (fun row => row.question != Input.letter letter .signatureVerified)
#guard binds (agreement :: receipt (some .registrar) 13 (.letter letter .signatureVerified) true "late check" :: lateLetter) letter == none
end Charter.Renewal.Example
