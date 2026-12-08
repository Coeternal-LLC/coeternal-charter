import Charter.Docket
import Charter.ExampleEvidence
import Law.Core.Governance

/-!
# Coeternal governance charter
Working draft · 8 December 2026

This draft gives the governance rules in the local Coeternal model a readable text and a corresponding Lean interpretation. The local source is `coeternal-charter-ts/src/model.ts`, a diagnostic assembled from the placeholder agreements, the Framework and subsequent decisions. Each article identifies the instrument on which it depends. An executed copy of the modeled text, or other evidence specified by the article, is needed before an example can establish an effect. The current edition describes the source's “now” snapshot. The launch edition describes a proposed arrangement after the handover. The caller selects the edition for analysis.
-/

namespace Charter
open Legislation

/-!
## I. Member action

Under the current Creator agreement, Rachel acts for Creator. Under the current Spirit agreement, Creator acts for Spirit. For each company, the modeled powers include binding the company, amending its agreement and dissolving it. The current Creator agreement also places transfer of the interest in Creator with Rachel. The current model identifies agreement sections 2.1–2.3 for representation, 3.7 for amendments, 3.6 for dissolution and Creator section 3.3 for transfer.
-/

def currentHolder : Principal → Actor | .creator => .rachel | .spirit => .creator

/-!
At launch each company is member managed. After the handover, the member acts by the procedure established for that company. Each action identifies its principal, transaction and subject. The two agreements supply separate bases for authority. A single resolution may record actions for both companies if the evidence establishes each company's part. A Creator agreement that itself records a specific designation can supply both kinds of evidence. Adoption of general procedural language alone supplies the agreement evidence.
-/

def launchAgreement (c : Principal) : Cond :=
  executed (.agreement c .launch) AND Term.read (Q.handover .signedTransferDelivered)

/-!
## II. The Director and the company record

The Director decides whether to retain or replace the manager and who succeeds the manager. A decision identifies the affected company and manager. The office records and signs the decision.
-/

def recordedDecision (c : Principal) (m : Motion c) : Cond :=
  under "II" define "Director decision signed through the office for this company and motion" as
    Term.read (Q.decision c m .directorResolved) AND Term.read (Q.signature c m .officeSignedRecord)

/-!
Recognizing the resulting record as the member's writing requires a basis applicable to that company. The diagnostic treats that recognition as an assumption. The launch examples supply a hypothetical instrument expressly recognizing it. The current edition records only a code-based manager review and leaves successor appointment open.
-/

def signatureRecognition (c : Principal) : Cond :=
  under "II" define "applicable writing-recognition text executed for this company" as
    executed (.recognition c)

/-!
The scope of matters reserved to the Director, the cadence and contents of review, and the auditor's appointment and access remain open. The rewrite follows the modeled Director-and-office path for a completed procedural act. It does not settle which matters others may initiate or execute.
-/

/-!
## III. Word as agent

The procedure delegates to Word only a task that must be performed by Word. The grant identifies the company and task. The modeled categories are service and notices, domain and email administration, the shared drive, the GitHub organization, model access and code signing. The stated reasons are vendor account-holder or contact requirements and, for code signing, the absence of an independent nonhuman signer.

The source traces the agency grant to Spirit. An instrument establishing Creator's side is required to establish a Creator delegation.
-/

def agencySource (c : Principal) : Cond :=
  match c with
  | .spirit => executed .agency
  | .creator => executed (.jointAgency .creator)

/-!
The draft leaves the competent judge of necessity open. Recording a delegation or a vendor account requirement does not resolve that question. The optional Director amendment, fixed renewal interval, revocation handle and ban on further delegation in the earlier pilot remain illustrative choices. This article does not enact them.

The following rule combines the decisions in Articles I–III for a particular company, edition and motion.
-/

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

/-!
For a Word mandate, the motion also identifies the task and the particular delegation.
-/

def necessaryTask (c : Principal) (task : Task) (serial : Nat) : Norm :=
  let m : Motion c := ⟨serial, .delegate task⟩
  let authorized := (management .launch c m).condition
  provision "III" when authorized yields .empowered forAct (.wordActs c m)

/-!
## IV. Code approval and migration

At launch Word alone approves code changes. The source also assigns approval of a successor-provider migration to Word. A change to Word's own role passes through the same approval arrangement, including a change that would dilute its approval power. The model treats this as a specifically assigned approval power under Spirit's launch arrangements. Article III still governs a new discretionary delegation.
-/

def approveChange (change : Change) : Norm :=
  provision "IV" when launchAgreement .spirit AND executed .agency AND executed .directorCharter
    yields .empowered forAct (.approve .word change)

/-!
For an office code change, the approved change must match the published change, and the public timelock must have elapsed. The executable condition uses the publication minute and a duration supplied by the applicable schedule. The draft specifies no duration. The change reader can also evaluate a window for a provider migration if one is proposed. Only code implementation has an express public-timelock basis in the source.
-/

def clearedChange (change : Change) : Cond :=
  under "IV" define "Word approved this change and its public window elapsed" as
    (approveChange change).condition AND Term.read (Q.approval change .signedApproval) AND
    Term.atLeast .clock (.plus (.read (Q.publication change .publishedAt)) (.read (Q.delay .windowLength)))

/-!
### Worked example

At minute 20, Word has signed change A and the public record shows change B at minute 15. Clearance of A remains unresolved. With a five-minute window, evidence that A was published at minute 15 establishes clearance. Publication at minute 16 leaves one minute to wait.
-/
namespace Fixtures
def changeRows := basis .spirit ++ [adopted .agency,
  observation (.approval (.code "a") .signedApproval) true "signed approval for a",
  observation (.delay .windowLength) 5 "illustrative agreement schedule",
  observation (.publication (.code "b") .publishedAt) 15 "publication for b"]
#guard (clearedChange (.code "a")).eval (records changeRows) view == none
#guard (clearedChange (.code "a")).eval (records (observation (.publication (.code "a") .publishedAt)
  15 "publication for a" :: changeRows)) view == some true
#guard (clearedChange (.code "a")).eval (records (observation (.publication (.code "a") .publishedAt)
  16 "later publication for a" :: changeRows)) view == some false
end Fixtures

/-!
## V. Trust and payments

Spirit, as settlor, may amend or revoke the revocable trust under its instrument.
-/

def settlor : Norm :=
  provision "V" when executed .trust yields .empowered forAct (.amendTrust .spirit)

/-!
The recorded governance decision says Word's manager is trustee. Under that reading, the person claiming to act must be the incumbent manager of Word at the time in question. The local authority table instead names Word as holder. These formulations have different consequences on succession. Confirm the appointment against the trust instrument before using this article. The executable example follows the manager-as-trustee reading.
-/

def trustee (person : String) : Norm :=
  provision "V" when executed .trust AND Term.read (Q.incumbency person .wordManager)
    yields .empowered forAct (.trustAdministration person)

/-!
The terms on which the trust may pay Word remain open. The trustee role and Word's interest as payee both matter. Evidence of incumbency alone cannot authorize a payment to Word.
-/

def payWord (p : String) (payment : Nat) : Norm :=
  provision "V" when (trustee p).condition AND .gap "V" "Trust payment standard and conflict procedure"
    yields .may forAct (.payWord payment)

/-!
## VI. Halt, release and access

Under the planned halt protocol the key holders halt operations and hand assets to the receiver named in the applicable order.
-/

def halt (id : Nat) (receiver : String) : Norm :=
  provision "VI" when executed .haltProtocol AND Term.read (Q.order id receiver .haltAndDeliver)
    yields .must forAct (.deliver .keyHolders id receiver)

/-!
Release follows the court's direction.
-/

def release (id : Nat) (receiver : String) : Norm :=
  provision "VI" when (halt id receiver).condition AND Term.read (Q.order id receiver .release)
    yields .may forAct (.release .chancery id receiver)

/-!
Preserve the private-record keys and scope receiver access to the particular request and record. The worked rule requires an order and a request for the same receiver. It models a court-documented request as one supported route. The diagnostic leaves the general requester unspecified. The protocol does not resolve the separate personal decryption access identified in the operational diagnostic.
-/

def privateRecord (id request : Nat) (receiver record : String) : Norm :=
  provision "VI" when (halt id receiver).condition AND Term.read (Q.access id request receiver record .recordRequested)
    yields .may forAct (.disclose .keyHolders id request receiver record)

/-!
## VII. Continuing duties

Spirit owes issuance of paid certificates as signed entries, fulfillment of paid print orders through StableMerch, and refunds for failed orders. It owes confidentiality of customer data. Deletion on request appears in the duties schedule, while the decisions schedule leaves the decision to honor a request unresolved. Both entries are preserved.

Creator is assigned annual Delaware tax for all three entities. Word is assigned their registered-agent renewals. Each calendar duty identifies the entity and year.
-/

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

/-!
The source leaves the halt plan open for certificates, orders, refunds, tax and renewals. A halt does not settle any of these duties in the modeled history. A performance record must identify the outstanding obligation. Custody, receipt admission and evidence of actual performance have to be supplied by the application.
-/

def DutyHistory (b : Book) (v : View Unit) :=
  Workflow (fun d => Established b v (duty d).condition)
    (fun d r => r = .discharged ∧ Established b v (.read (Q.performance d .performed)))
    (fun _ _ => False)

/-!
## VIII. Property and overflow

The diagnostic attributes one-off order addresses to Spirit, the Creator and Spirit wallets to their respective companies, the USD trust account to the trust, and Word's USD account to Word. Title to the office treasury, overflow wallet and gas remains open. Wallet access is separately recorded in the operational diagnostic.
-/

def scheduledOwner : Asset → Option Owner
  | .orderAddress _ | .spiritWallet => some (.entity .spirit)
  | .creatorWallet => some (.entity .creator)
  | .wordUSD => some (.entity .word)
  | .trustUSD => some .trust
  | .treasury | .overflow | .gas => none

/-!
The proposed sweep concerns the balance above USD 10,000. Exactly USD 10,000 does not trigger it. The executable test takes a dated USD valuation in cents.
-/

def overflowTriggered (snapshot : Nat) : Cond :=
  under "VIII" define "observed treasury value exceeds ten thousand dollars" as
    .less (.literal 1000000) (.read (Q.treasurySnapshot snapshot .usdCents))

def overflowCents (snapshot : Nat) : Term Q (.quantity .cents) :=
  .minus (.read (Q.treasurySnapshot snapshot .usdCents)) (.literal 1000000)

/-!
The recipient, terms preventing unintended ownership, any threshold adjustment and the corresponding trust rule remain open. A balance observation establishes no entitlement to receive the excess.
-/

def distributableOverflow (snapshot : Nat) : Cond :=
  overflowTriggered snapshot AND .gap "VIII" "Recipient and terms of overflow distribution"

/-!
## IX. Other instruments and outstanding questions

The Word agreement is the modeled basis for Rachel to bind Word.
-/

def bindWord : Norm :=
  provision "IX" when executed .wordAgreement yields .empowered forAct (.bindWord .rachel)

/-!
The federal EIN designation is recorded separately.
-/

def einParty : Norm :=
  provision "IX" when executed .federalDesignation yields .countsAs forAct (.einParty .rachel)

/-!
The model attributes judicial dissolution to Chancery and certificate cancellation to the Attorney General. The corresponding Lean entries recognize case- and entity-specific public acts. This charter confers neither office.
-/

def judicialDecree (id : Nat) (c : Entity) : Norm :=
  provision "IX" when Term.read (Q.publicAct id c .decreeEntered)
    yields .countsAs forAct (.judicialDecree .chancery id c)

def cancellation (id : Nat) (c : Entity) : Norm :=
  provision "IX" when Term.read (Q.publicAct id c .cancellationEntered)
    yields .countsAs forAct (.cancelCertificate .attorneyGeneral id c)

/-!
The local source also leaves open the question Word would put to Chancery and the carryover of dissolution rules concerning insolvency, legal compulsion and model welfare.

The proposed vendor-account transfers and circular EIN and tax arrangement remain assumptions. Questions of law, executed instruments and actual corporate status were outside this transcription. The runnable docket lists those assumptions alongside policy choices so that a reader can distinguish the evidence still needed.
-/

end Charter
