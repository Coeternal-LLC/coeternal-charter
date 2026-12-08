import Charter.Docket
import Law.Core.Governance
namespace Charter
open Legislation

/- I–II. Each company has its own agreement. In the current diagnostic Rachel acts
for Creator and Creator acts for Spirit. At launch both members act by procedure. -/
def currentHolder : Principal → Actor | .creator => .rachel | .spirit => .creator

def signatureRecognition (c : Principal) : Cond :=
  under "II" define "applicable writing-recognition text executed for this company" as
    executed (.recognition c)

def launchAgreement (c : Principal) : Cond :=
  executed (.agreement c .launch) AND Term.read (Q.handover .signedTransferDelivered)

def recordedDecision (c : Principal) (m : Motion c) : Cond :=
  under "II" define "Director decision signed through the office for this company and motion" as
    Term.read (Q.decision c m .directorResolved) AND Term.read (Q.signature c m .officeSignedRecord)

def agencySource (c : Principal) : Cond :=
  match c with
  | .spirit => executed .agency
  | .creator => executed (.jointAgency .creator)

def management (e : Edition) (c : Principal) (m : Motion c) : Norm := Id.run do
  let officeMatter := match m.business with
    | .appointSuccessor _ | .retainManager _ | .replaceManager _ => true
    | _ => false
  let who := if e == .current then currentHolder c else if officeMatter then .director else .memberProcedure
  let basis := executed (.agreement c e)
  let condition : Cond := match e, m.business with
    | .current, .delegate _ => .gap "III" "No current Word agency grant in the diagnostic"
    | .current, .appointSuccessor _ => .gap "II" "Current appointment authority open"
    | .current, .retainManager _ | .current, .replaceManager _ => .gap "II" "Current Director review is authorized only in code"
    | .current, _ => basis
    | .launch, .delegate _ => launchAgreement c AND executed .directorCharter AND recordedDecision c m AND
      signatureRecognition c AND agencySource c AND Issue.necessity.unresolved
    | .launch, _ => launchAgreement c AND executed .directorCharter AND recordedDecision c m AND signatureRecognition c
  return provision "I–II" when condition yields .empowered forAct (.exercise who c m)

/- III. A shared document can supply evidence for both principals. One entry
still concerns one principal. The underlying grant to act for Creator is open. -/
def necessaryTask (c : Principal) (task : Task) (serial : Nat) : Norm :=
  let m : Motion c := ⟨serial, .delegate task⟩
  let authorized := (management .launch c m).condition
  provision "III" when authorized yields .empowered forAct (.wordActs c m)

/- IV. Word approves alone. The public window conditions implementation.
The scope extension to provider migration is recorded in the local model. -/
def approveChange (change : Change) : Norm :=
  provision "IV" when launchAgreement .spirit AND executed .agency AND executed .directorCharter
    yields .empowered forAct (.approve .word change)

def clearedChange (change : Change) : Cond :=
  under "IV" define "Word approved this change and its public window elapsed" as
    (approveChange change).condition AND Term.read (Q.approval change .signedApproval) AND
    Term.atLeast .clock (.plus (.read (Q.publication change .publishedAt)) (.read (Q.delay .windowLength)))

/- V. The decision text names the incumbent of Word's manager office as trustee.
The beneficiary, payment standard and applicable approvals remain open. -/
def trustee (person : String) : Norm :=
  provision "V" when executed .trust AND Term.read (Q.incumbency person .wordManager)
    yields .empowered forAct (.trustAdministration person)
def settlor : Norm :=
  provision "V" when executed .trust yields .empowered forAct (.amendTrust .spirit)
def payWord (p : String) (payment : Nat) : Norm :=
  provision "V" when (trustee p).condition AND .gap "V" "Trust payment standard and conflict procedure"
    yields .may forAct (.payWord payment)

/- VI. External orders are evidence, never powers conferred on a court by this charter. -/
def halt (id : Nat) (receiver : String) : Norm :=
  provision "VI" when executed .haltProtocol AND Term.read (Q.order id receiver .haltAndDeliver)
    yields .must forAct (.deliver .keyHolders id receiver)
def release (id : Nat) (receiver : String) : Norm :=
  provision "VI" when (halt id receiver).condition AND Term.read (Q.order id receiver .release)
    yields .may forAct (.release .chancery id receiver)
def privateRecord (id request : Nat) (receiver record : String) : Norm :=
  provision "VI" when (halt id receiver).condition AND Term.read (Q.access id request receiver record .recordRequested)
    yields .may forAct (.disclose .keyHolders id request receiver record)

/- VII. Assign each identified obligation to the responsible company. -/
def duty (d : Obligation) : Norm := Id.run do
  let (debtor, trigger) : Entity × Cond := match d with
    | .certificate i => (.spirit, .read (Q.sale i .certificatePaid))
    | .print i => (.spirit, .read (Q.sale i .printPaid))
    | .refund i => (.spirit, .read (Q.sale i .orderFailed))
    | .privacy i => (.spirit, .read (Q.customerData i .held))
    | .deletion i => (.spirit, .both (.read (Q.deletionRequest i .received)) (.gap "VII" "Decision on honoring deletion requests"))
    | .annualTax c y => (.creator, .read (Q.calendar c y .annualTaxDue))
    | .renewal c y => (.word, .read (Q.calendar c y .agentRenewalDue))
  return provision "VII" when trigger yields .must forAct (.perform debtor d)

def DutyHistory (b : Book) (v : View Unit) :=
  Workflow (fun d => Established b v (duty d).condition)
    (fun d r => r = .discharged ∧ Established b v (.read (Q.performance d .performed)))
    (fun _ _ => False)

/- VIII. Owner here is the allocation reported in the draft. A ledger balance is
an observation and does not confer ownership. The destination remains open. -/
def scheduledOwner : Asset → Option Owner
  | .orderAddress _ | .spiritWallet => some (.entity .spirit)
  | .creatorWallet => some (.entity .creator)
  | .wordUSD => some (.entity .word)
  | .trustUSD => some .trust
  | .treasury | .overflow | .gas => none

def overflowTriggered (snapshot : Nat) : Cond :=
  under "VIII" define "observed treasury value exceeds ten thousand dollars" as
    .less (.literal 1000000) (.read (Q.treasurySnapshot snapshot .usdCents))

def overflowCents (snapshot : Nat) : Term Q (.quantity .cents) :=
  .minus (.read (Q.treasurySnapshot snapshot .usdCents)) (.literal 1000000)

def distributableOverflow (snapshot : Nat) : Cond :=
  overflowTriggered snapshot AND .gap "VIII" "Recipient and terms of overflow distribution"

/- IX. These background entries express what the diagnostic attributes to
other instruments. External acts enter only through the identified case record. -/
def bindWord : Norm :=
  provision "IX" when executed .wordAgreement yields .empowered forAct (.bindWord .rachel)
def einParty : Norm :=
  provision "IX" when executed .federalDesignation yields .countsAs forAct (.einParty .rachel)
def judicialDecree (id : Nat) (c : Entity) : Norm :=
  provision "IX" when Term.read (Q.publicAct id c .decreeEntered)
    yields .countsAs forAct (.judicialDecree .chancery id c)
def cancellation (id : Nat) (c : Entity) : Norm :=
  provision "IX" when Term.read (Q.publicAct id c .cancellationEntered)
    yields .countsAs forAct (.cancelCertificate .attorneyGeneral id c)

end Charter
