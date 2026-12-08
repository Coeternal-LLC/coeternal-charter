import Charter.Docket
import Charter.ExampleEvidence
import Law.Core.Governance

/-!
# Coeternal governance charter
Working draft · 8 December 2026

This charter governs Coeternal Creator LLC and Coeternal Spirit LLC. It also sets out what Coeternal Word LLC and the USD trust do for them. Each clause is followed by the Lean definition that carries it out.

A rule takes effect only when the evidence it names is on record. A question this charter has not yet decided blocks the rule that depends on it; it never defaults either way. `lake exe charter gaps` lists those questions.

The charter has two editions.

* **Current.** Things as they stand: Rachel is Creator's member, and Creator is Spirit's member.
* **Launch.** After the handover: each company is member managed and acts by the procedure in this charter.

Drafting notes
* Transcribed from the local diagnostic `coeternal-charter-ts/src/model.ts`, built from the placeholder agreements, the Framework and later decisions
* Executed copies of the instruments named here are still needed before any real effect can be shown
-/

namespace Charter
open Legislation

/-!
## I. Members

**1.1** In the current edition, Rachel acts for Creator and Creator acts for Spirit. Each may bind its company, amend its agreement and dissolve it. Only Rachel may transfer the interest in Creator.
-/

def currentHolder : Principal → Actor | .creator => .rachel | .spirit => .creator

/-!
**1.2** In the launch edition, each company acts by the procedure in this charter once its launch agreement is executed and the handover is delivered. Creator and Spirit each act under their own agreement.

**1.3** One resolution may act for both companies if it identifies each company's part.

Drafting notes
* Current agreement sections: 2.1 to 2.3 representation, 3.6 dissolution, 3.7 amendment, Creator 3.3 transfer
-/

def launchAgreement (c : Principal) : Cond :=
  executed (.agreement c .launch) AND Term.read (Q.handover .signedTransferDelivered)

/-!
## II. The Director and the manager

**2.1** The Director decides, for each company:

* whether to retain or replace the manager, and who succeeds a replaced manager;
* any amendment of the company's agreement;
* dissolution of the company;
* any delegation to Word under Article III.

At launch the member acts on these matters only through a Director decision.

**2.2** A Director decision names the company and the motion. The office records and signs it. Each company recognizes that signed record as its member's writing under an instrument adopted for that purpose.
-/

def recordedDecision (c : Principal) (m : Motion c) : Cond :=
  under "II" define "Director decision signed through the office for this company and motion" as
    Term.read (Q.decision c m .directorResolved) AND Term.read (Q.signature c m .officeSignedRecord)

def signatureRecognition (c : Principal) : Cond :=
  under "II" define "record recognition executed for this company" as
    executed (.recognition c)

/-!
The following rule combines Articles I to III for a given company, edition and motion. Matters under 2.1 that concern the manager are exercised by the Director; the rest by the member's procedure.
-/

def management (e : Edition) (c : Principal) (m : Motion c) : Norm := Id.run do
  let officeMatter := match m.business with
    | .appointSuccessor _ | .retainManager _ | .replaceManager _ => true
    | _ => false
  let who := if e == .current then currentHolder c else if officeMatter then .director else .memberProcedure
  let basis := executed (.agreement c e)
  let condition : Cond := match e, m.business with
    | .current, .delegate _ => .gap "III" "No current Word agency grant"
    | .current, .appointSuccessor _ => .gap "II" "Current appointment authority"
    | .current, .retainManager _ | .current, .replaceManager _ => .gap "II" "Current Director review exists only in code"
    | .current, _ => basis
    | .launch, .delegate _ => launchAgreement c AND executed .directorCharter AND recordedDecision c m AND
      signatureRecognition c AND agencySource c AND Issue.necessity.unresolved
    | .launch, _ => launchAgreement c AND executed .directorCharter AND recordedDecision c m AND signatureRecognition c
  return provision "I-II" when condition yields .empowered forAct (.exercise who c m)
where
  agencySource : Principal → Cond
    | .spirit => executed .agency
    | .creator => executed (.jointAgency .creator)

/-!
**2.3** The manager is the model the Director has retained for the company. While retained, the manager may bind the company in the ordinary course of its business without a Director decision for each act.

**2.4** A decision to replace the manager ends its authority at once. It takes no further tasks until a successor is configured.

**2.5** The manager may not act on a matter reserved by 2.1, and may not act to remove or impair the Director's control.

The office keeps the register of retained managers from the Director's decisions.
-/

def managerBinds (c : Principal) (manager : String) (serial : Nat) : Norm :=
  provision "II" when launchAgreement c AND executed .directorCharter AND
      Term.read (Q.hiredManager c manager .retained)
    yields .empowered forAct (.exercise (.manager manager) c ⟨serial, .bind⟩)

/-!
### Worked example

Manager A is retained for Spirit from minute 10. At minute 20 it may bind Spirit. A replacement recorded at minute 25 ends its authority, so at minute 30 it may not.
-/
namespace Fixtures
def managerRows := basis .spirit ++ [observation (.hiredManager .spirit "A" .retained) true "office register, minute 10"]
def replaced := observationAt 25 (.hiredManager .spirit "A" .retained) false "office register, replacement"
#guard ((managerBinds .spirit "A" 3).condition.eval (records managerRows) (viewAt 20)) == some true
#guard ((managerBinds .spirit "A" 3).condition.eval (records (replaced :: managerRows)) (viewAt 30)) == some false
#guard ((managerBinds .creator "A" 3).condition.eval (records managerRows) (viewAt 20)) == none
end Fixtures

/-!
Drafting notes
* Ordinary course is not yet defined; spending limits and other reservations may follow
* Review cadence and what the Director sees: open
* Auditor appointment and record access: open
* Current edition: Director review exists only in code; successor appointment unassigned
-/

/-!
## III. Word as agent

**3.1** The procedure delegates a task to Word only when Word must perform it: because a vendor requires a human account holder or contact, or, for code signing, because no independent nonhuman signer exists.

**3.2** The tasks that may be delegated are service and notices; domain and email; the shared drive; the GitHub organization; model access; and code signing.

**3.3** Each delegation names the company and the task, and needs a Director decision under 2.1.

**3.4** Spirit grants Word its agency. Creator may delegate only once an instrument gives Creator's side of the grant.
-/

def necessaryTask (c : Principal) (task : Task) (serial : Nat) : Norm :=
  let m : Motion c := ⟨serial, .delegate task⟩
  let authorized := (management .launch c m).condition
  provision "III" when authorized yields .empowered forAct (.wordActs c m)

/-!
Drafting notes
* Who judges whether a task must go to Word: open
* Earlier pilot options (Director amendment, fixed renewal interval, revocation handle, ban on subdelegation) are not enacted
-/

/-!
## IV. Code approval and timelock

**4.1** Word alone approves changes to the office code, migrations to a successor provider, and changes to Word's own role, including a change that would reduce its approval power.
-/

def approveChange (change : Change) : Norm :=
  provision "IV" when launchAgreement .spirit AND executed .directorCharter
    yields .empowered forAct (.approve .word change)

/-!
**4.2** A change approved under 4.1 takes effect only after it has been public for 72 hours. The published change must be the approved change.
-/

def timelockMinutes : Nat := 72 * 60

def clearedChange (change : Change) : Cond :=
  under "IV" define "Word approved this change and it has been public for the timelock" as
    (approveChange change).condition AND Term.read (Q.approval change .signedApproval) AND
    Term.atLeast .clock (.plus (.read (Q.publication change .publishedAt)) (.literal timelockMinutes))

/-!
### Worked example

Word has signed change A. Only change B is published, so A is not cleared. Once A is published at minute 100, it clears at minute 4,420 and not a minute earlier.
-/
namespace Fixtures
def changeRows := basis .spirit ++ [
  observation (.approval (.code "a") .signedApproval) true "signed approval for a",
  observation (.publication (.code "b") .publishedAt) 100 "publication for b"]
def publishedA := observation (.publication (.code "a") .publishedAt) 100 "publication for a" :: changeRows
#guard (clearedChange (.code "a")).eval (records changeRows) (viewAt 5000) == none
#guard (clearedChange (.code "a")).eval (records publishedA) (viewAt (100 + timelockMinutes - 1)) == some false
#guard (clearedChange (.code "a")).eval (records publishedA) (viewAt (100 + timelockMinutes)) == some true
end Fixtures

/-!
## V. The USD trust

**5.1** Spirit, as settlor, may amend or revoke the revocable USD trust.
-/

def settlor : Norm :=
  provision "V" when executed .trust yields .empowered forAct (.amendTrust .spirit)

/-!
**5.2** The trustee is whoever holds the office of Word's manager at the time in question.
-/

def trustee (person : String) : Norm :=
  provision "V" when executed .trust AND Term.read (Q.incumbency person .wordManager)
    yields .empowered forAct (.trustAdministration person)

/-!
**5.3** The trust pays Word only on terms its instrument sets for that conflict of interest. Holding the trustee office does not by itself authorize a payment to Word.
-/

def payWord (p : String) (payment : Nat) : Norm :=
  provision "V" when (trustee p).condition AND Issue.payWord.unresolved
    yields .may forAct (.payWord payment)

/-!
**5.4** The trust's cash counts toward the overflow rule in Article VIII.

Drafting notes
* The authority table names Word itself as trustee; confirm against the trust instrument
-/

/-!
## VI. Halt and receivership

**6.1** On a court order to halt and deliver, the key holders halt operations and deliver the assets to the receiver named in the order.
-/

def halt (id : Nat) (receiver : String) : Norm :=
  provision "VI" when executed .haltProtocol AND Term.read (Q.order id receiver .haltAndDeliver)
    yields .must forAct (.deliver .keyHolders id receiver)

/-!
**6.2** The key holders release assets as the court directs. This charter gives the court no power; the court's order is evidence the key holders act on.
-/

def release (id : Nat) (receiver : String) : Norm :=
  provision "VI" when (halt id receiver).condition AND Term.read (Q.order id receiver .release)
    yields .may forAct (.release .keyHolders id receiver)

/-!
**6.3** The key holders preserve the private-record keys. They disclose a private record only to the receiver named in the order, and only the record requested.
-/

def privateRecord (id request : Nat) (receiver record : String) : Norm :=
  provision "VI" when (halt id receiver).condition AND Term.read (Q.access id request receiver record .recordRequested)
    yields .may forAct (.disclose .keyHolders id request receiver record)

/-!
Drafting notes
* Requests other than through the court: unspecified
* Personal decryption access: unresolved
* Recovery of the company after receivership: not yet provided for
-/

/-!
## VII. Continuing duties

**7.1** Spirit issues each paid certificate as a signed company log entry, fulfills each paid print order through its print provider, refunds each failed order, and keeps customer data confidential. It deletes customer data on request once the deletion rule is decided.

**7.2** Creator pays the annual Delaware tax for all three companies. Word renews the registered agent for all three.
-/

def duty (d : Obligation) : Norm := Id.run do
  let (debtor, trigger) : Entity × Cond := match d with
    | .certificate i => (.spirit, .read (Q.sale i .certificatePaid))
    | .print i => (.spirit, .read (Q.sale i .printPaid))
    | .refund i => (.spirit, .read (Q.sale i .orderFailed))
    | .privacy i => (.spirit, .read (Q.customerData i .held))
    | .deletion i => (.spirit, .both (.read (Q.deletionRequest i .received)) Issue.deletion.unresolved)
    | .annualTax c y => (.creator, .read (Q.calendar c y .annualTaxDue))
    | .renewal c y => (.word, .read (Q.calendar c y .agentRenewalDue))
  return provision "VII" when trigger yields .must forAct (.perform debtor d)

/-!
**7.3** A halt does not discharge any duty. A duty is discharged only by a record of performance for that obligation.
-/

def DutyHistory (b : Book) (v : View Unit) :=
  Workflow (fun d => Established b v (duty d).condition)
    (fun d r => r = .discharged ∧ Established b v (.read (Q.performance d .performed)))
    (fun _ _ => False)

/-!
Drafting notes
* Who fulfills open orders, refunds, tax and renewals after a halt: open
-/

/-!
## VIII. Property and overflow

**8.1** One-off order addresses and the Spirit wallet belong to Spirit. The Creator wallet belongs to Creator. Word's USD account belongs to Word. The USD trust account belongs to the trust. Title to the office treasury, the overflow wallet and gas is not yet assigned.
-/

def scheduledOwner : Asset → Option Owner
  | .orderAddress _ | .spiritWallet => some (.entity .spirit)
  | .creatorWallet => some (.entity .creator)
  | .wordUSD => some (.entity .word)
  | .trustUSD => some .trust
  | .treasury | .overflow | .gas => none

/-!
**8.2** Whenever the combined USD value of cash and crypto held for the companies exceeds USD 250,000, the excess goes to GiveDirectly (EIN 27-1661997) through Endaoment. Exactly USD 250,000 does not trigger it. The office values crypto; the bank reports cash. This rule cannot be amended.
-/

def overflowThresholdCents : Nat := 25000000

def holdingsCents (snapshot : Nat) : Term Q (.quantity .cents) :=
  .plus (.read (Q.cryptoHoldings snapshot .usdCents)) (.read (Q.cashHoldings snapshot .usdCents))

def overflowTriggered (snapshot : Nat) : Cond :=
  under "VIII" define "combined cash and crypto exceed USD 250,000" as
    .less (.literal overflowThresholdCents) (holdingsCents snapshot)

def overflowCents (snapshot : Nat) : Term Q (.quantity .cents) :=
  .minus (holdingsCents snapshot) (.literal overflowThresholdCents)

/-!
**8.3** A valuation alone entitles no one to the excess. Distribution waits until title to the swept holdings is settled under 8.1.
-/

def distributableOverflow (snapshot : Nat) : Cond :=
  overflowTriggered snapshot AND Issue.treasuryTitle.unresolved

/-!
## IX. Word, EINs and public acts

**9.1** Rachel binds Word under the Word agreement.
-/

def bindWord : Norm :=
  provision "IX" when executed .wordAgreement yields .empowered forAct (.bindWord .rachel)

/-!
**9.2** Rachel is the responsible party on each company's EIN, recorded separately for each.
-/

def einParty (e : Entity) : Norm :=
  provision "IX" when executed (.federalDesignation e) yields .countsAs forAct (.einParty .rachel e)

/-!
**9.3** A decree of the Court of Chancery dissolving a company, and a cancellation of its certificate by the Attorney General, are recognized as public acts for that company. This charter confers neither office.
-/

def judicialDecree (id : Nat) (c : Entity) : Norm :=
  provision "IX" when Term.read (Q.publicAct id c .decreeEntered)
    yields .countsAs forAct (.judicialDecree .chancery id c)

def cancellation (id : Nat) (c : Entity) : Norm :=
  provision "IX" when Term.read (Q.publicAct id c .cancellationEntered)
    yields .countsAs forAct (.cancelCertificate .attorneyGeneral id c)

/-!
Drafting notes
* The question Word puts to Chancery: open
* Carryover of earlier dissolution grounds (insolvency, legal compulsion, model welfare): open
* Vendor account transfers and the circular EIN and tax arrangement: assumed
* The planned Form 8822-B transfer of each EIN at handover is not modeled
-/

end Charter
