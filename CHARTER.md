<!-- Generated from Charter.lean -->

# Governance charter
Working draft · 8 December 2026

This charter governs the Holding Company and the Operating Company. The Administrative Agent is a separate entity. The [designation schedule](https://github.com/Coeternal-LLC/coeternal-charter/blob/main/docs/Designation%20schedule.md) identifies the three entities and the Founding Member. In clauses 7.2 and 9.2, “the entity” means each of the three entities separately. The current edition governs before handover. The launch edition governs upon execution and delivery under clause 1.2.

## I. Membership

### 1.1 Current members

The member of the Holding Company is the Founding Member. The member of the Operating Company is the Holding Company. The current member has power to bind the company when the current operating agreement has been executed. The current member has power to amend the operating agreement when the current operating agreement has been executed. The current member has power to dissolve the company when the current operating agreement has been executed. The Founding Member has power to transfer the interest in the Holding Company when the current operating agreement has been executed.

<details><summary>Lean definitions</summary>

```lean
def currentHolder : Principal → Actor | .holding => .founder | .operating => .holding

phrasebook HoldingMemberTerms where
  | "The member of the Holding Company" => currentHolder .holding
  | "the Founding Member" => Actor.founder

theorem holdingMember :
  legal_fact "The member of the Holding Company is the Founding Member." using HoldingMemberTerms() := rfl

phrasebook OperatingMemberTerms where
  | "The member of the Operating Company" => currentHolder .operating
  | "the Holding Company" => Actor.holding

theorem operatingMember :
  legal_fact "The member of the Operating Company is the Holding Company." using OperatingMemberTerms() := rfl

phrasebook CurrentBindTerms (c : Principal) (serial : Nat) where
  | "The current member" => currentHolder c
  | "bind the company" => fun (actor : Actor) => (.exercise actor c ⟨serial, .bind⟩ : Effect)
  | "the current operating agreement has been executed" => (executed (.agreement c .current) : Cond)

def currentBind (c : Principal) (serial : Nat) : Norm :=
  legal_rule "1.1" "The current member has power to bind the company when the current operating agreement has been executed." using CurrentBindTerms(c, serial)

phrasebook CurrentAmendTerms (c : Principal) (serial : Nat) where
  | "The current member" => currentHolder c
  | "amend the operating agreement" => fun (actor : Actor) => (.exercise actor c ⟨serial, .amendAgreement⟩ : Effect)
  | "the current operating agreement has been executed" => (executed (.agreement c .current) : Cond)

def currentAmend (c : Principal) (serial : Nat) : Norm :=
  legal_rule "1.1" "The current member has power to amend the operating agreement when the current operating agreement has been executed." using CurrentAmendTerms(c, serial)

phrasebook CurrentDissolveTerms (c : Principal) (serial : Nat) where
  | "The current member" => currentHolder c
  | "dissolve the company" => fun (actor : Actor) => (.exercise actor c ⟨serial, .dissolve⟩ : Effect)
  | "the current operating agreement has been executed" => (executed (.agreement c .current) : Cond)

def currentDissolve (c : Principal) (serial : Nat) : Norm :=
  legal_rule "1.1" "The current member has power to dissolve the company when the current operating agreement has been executed." using CurrentDissolveTerms(c, serial)

phrasebook CurrentTransferTerms (serial : Nat) where
  | "The Founding Member" => currentHolder .holding
  | "transfer the interest in the Holding Company" => fun (actor : Actor) => (.exercise actor .holding ⟨serial, .transferInterest rfl⟩ : Effect)
  | "the current operating agreement has been executed" => (executed (.agreement .holding .current) : Cond)

def currentTransfer (serial : Nat) : Norm :=
  legal_rule "1.1" "The Founding Member has power to transfer the interest in the Holding Company when the current operating agreement has been executed." using CurrentTransferTerms(serial)
```

</details>

### 1.2 Handover

The member shall act through the charter procedure when the company has executed its launch agreement and the signed transfer has been delivered.

<details><summary>Lean definitions</summary>

```lean
phrasebook LaunchAgreementTerms (c : Principal) where
  | "the company has executed its launch agreement" => (executed (.agreement c .launch) : Cond)
  | "the signed transfer has been delivered" => (Term.read (Q.handover .signedTransferDelivered) : Cond)

def launchAgreement (c : Principal) : Cond :=
  legal_condition "the company has executed its launch agreement and the signed transfer has been delivered" using LaunchAgreementTerms(c)

phrasebook HandoverProcedureTerms (c : Principal) where
  | "The member" => Actor.memberProcedure
  | "act through the charter procedure" => fun (actor : Actor) => (.useProcedure actor c : Effect)
  | "the company has executed its launch agreement" => (executed (.agreement c .launch) : Cond)
  | "the signed transfer has been delivered" => (Term.read (Q.handover .signedTransferDelivered) : Cond)

def handoverProcedure (c : Principal) : Norm :=
  legal_rule "1.2" "The member shall act through the charter procedure when the company has executed its launch agreement and the signed transfer has been delivered." using HandoverProcedureTerms(c)
```

</details>

### 1.3 Joint resolutions

The office may record a joint resolution for the company when the resolution identifies the company by motion.

<details><summary>Lean definitions</summary>

```lean
phrasebook JointDecisionTerms (c : Principal) (m : Motion c) where
  | "The office" => Actor.office
  | "record a joint resolution for the company" => fun (actor : Actor) => (.recordPart actor c m : Effect)
  | "the resolution identifies the company by motion" => (Term.read (Q.decision c m .directorResolved) : Cond)

def jointDecision (c : Principal) (m : Motion c) : Norm :=
  legal_rule "1.3" "The office may record a joint resolution for the company when the resolution identifies the company by motion." using JointDecisionTerms(c, m)
```

</details>

## II. Management

### 2.1 Reserved business

Reserved matters comprise retention of the manager, replacement of the manager, appointment of a successor manager, amendment of the operating agreement, dissolution of the company and delegation under Article III. The member shall obtain a Director decision for the motion when the launch agreement is in effect and the motion concerns reserved business.

<details><summary>Lean definitions</summary>

```lean
inductive Matter where
  | retention | replacement | succession | amendment | dissolution | delegation | ordinary | transfer
  deriving DecidableEq

def matter {c : Principal} : Business c → Matter
  | .retainManager _ => .retention
  | .replaceManager _ => .replacement
  | .appointSuccessor _ => .succession
  | .amendAgreement => .amendment
  | .dissolve => .dissolution
  | .delegate _ => .delegation
  | .bind => .ordinary
  | .transferInterest _ => .transfer

def reservedMatter : Matter → Bool
  | .ordinary | .transfer => false
  | _ => true

def reserved {c : Principal} (b : Business c) := reservedMatter (matter b)

phrasebook DirectorMattersTerms where
  | "Reserved matters" => fun m => reservedMatter m = true
  | "retention of the manager" => Matter.retention
  | "replacement of the manager" => Matter.replacement
  | "appointment of a successor manager" => Matter.succession
  | "amendment of the operating agreement" => Matter.amendment
  | "dissolution of the company" => Matter.dissolution
  | "delegation under Article III" => Matter.delegation

theorem directorMatters :
  legal_fact "Reserved matters comprise retention of the manager, replacement of the manager, appointment of a successor manager, amendment of the operating agreement, dissolution of the company and delegation under Article III." using DirectorMattersTerms() := by
    intro m
    cases m <;> unfold DirectorMattersTerms.«Reserved matters» <;> decide

phrasebook DirectorProcedureTerms (c : Principal) (m : Motion c) where
  | "The member" => Actor.memberProcedure
  | "obtain a Director decision for the motion" => fun (actor : Actor) => (.obtainDecision actor c m : Effect)
  | "the launch agreement is in effect" => (launchAgreement c : Cond)
  | "the motion concerns reserved business" => (Term.literal (reserved m.business) : Cond)

def directorProcedure (c : Principal) (m : Motion c) : Norm :=
  legal_rule "2.1" "The member shall obtain a Director decision for the motion when the launch agreement is in effect and the motion concerns reserved business." using DirectorProcedureTerms(c, m)
```

</details>

### 2.2 Decisions and signatures

The signed decision is recognized as the written act of the member when the Director has resolved the motion for the company and the office has signed the record for that motion and the company has executed its recognition instrument.

<details><summary>Lean definitions</summary>

```lean
phrasebook RecordedDecisionTerms (c : Principal) (m : Motion c) where
  | "the Director has resolved the motion for the company" => (Term.read (Q.decision c m .directorResolved) : Cond)
  | "the office has signed the record for that motion" => (Term.read (Q.signature c m .officeSignedRecord) : Cond)

def recordedDecision (c : Principal) (m : Motion c) : Cond :=
  legal_condition "the Director has resolved the motion for the company and the office has signed the record for that motion" using RecordedDecisionTerms(c, m)

def signatureRecognition (c : Principal) : Cond := executed (.recognition c)

phrasebook DecisionWritingTerms (c : Principal) (m : Motion c) where
  | "The signed decision" => m
  | "the written act of the member" => fun (actor : Motion c) => (.memberWriting c actor : Effect)
  | "the Director has resolved the motion for the company" => (Term.read (Q.decision c m .directorResolved) : Cond)
  | "the office has signed the record for that motion" => (Term.read (Q.signature c m .officeSignedRecord) : Cond)
  | "the company has executed its recognition instrument" => (signatureRecognition c : Cond)

def decisionWriting (c : Principal) (m : Motion c) : Norm :=
  legal_rule "2.2" "The signed decision is recognized as the written act of the member when the Director has resolved the motion for the company and the office has signed the record for that motion and the company has executed its recognition instrument." using DecisionWritingTerms(c, m)

def management (e : Edition) (c : Principal) (m : Motion c) : Norm := Id.run do
  if e == .current then
    match m.business with
    | .bind => return currentBind c m.serial
    | .amendAgreement => return currentAmend c m.serial
    | .dissolve => return currentDissolve c m.serial
    | .transferInterest h =>
      match c, h with
      | .holding, rfl => return currentTransfer m.serial
    | _ => pure ()
  let officeMatter := match m.business with
    | .appointSuccessor _ | .retainManager _ | .replaceManager _ => true
    | _ => false
  let who := if e == .current then currentHolder c else if officeMatter then .director else .memberProcedure
  let basis := executed (.agreement c e)
  let condition : Cond := match e, m.business with
    | .current, .delegate _ => .gap "III" "No current Administrative Agent agency grant"
    | .current, .appointSuccessor _ => .gap "II" "Current appointment authority"
    | .current, .retainManager _ | .current, .replaceManager _ => .gap "II" "Current Director review exists only in code"
    | .current, _ => basis
    | .launch, .delegate _ => launchAgreement c AND executed .directorCharter AND recordedDecision c m AND
      signatureRecognition c AND agencySource c AND Issue.necessity.unresolved
    | .launch, _ => launchAgreement c AND executed .directorCharter AND recordedDecision c m AND signatureRecognition c
  return provision "I-II" when condition yields .empowered forAct (.exercise who c m)
where
  agencySource : Principal → Cond
    | .operating => executed .agency
    | .holding => executed (.jointAgency .holding)
```

</details>

### 2.3 Ordinary business

The retained manager has power to bind the company in the ordinary course when the launch agreement is in effect and the Director charter has been executed and the office register shows the manager as retained.

<details><summary>Lean definitions</summary>

```lean
phrasebook ManagerBindsTerms (c : Principal) (manager : String) (serial : Nat) where
  | "The retained manager" => Actor.manager manager
  | "bind the company in the ordinary course" => fun (actor : Actor) => (.exercise actor c ⟨serial, .bind⟩ : Effect)
  | "the launch agreement is in effect" => (launchAgreement c : Cond)
  | "the Director charter has been executed" => (executed .directorCharter : Cond)
  | "the office register shows the manager as retained" => (Term.read (Q.hiredManager c manager .retained) : Cond)

def managerBinds (c : Principal) (manager : String) (serial : Nat) : Norm :=
  legal_rule "2.3" "The retained manager has power to bind the company in the ordinary course when the launch agreement is in effect and the Director charter has been executed and the office register shows the manager as retained." using ManagerBindsTerms(c, manager, serial)
```

</details>

### 2.4 Replacement

The replaced manager shall not undertake further tasks for the company when the office records the replacement. The office shall not assign new work to the successor when the office records the replacement and it is false that the successor has been configured.

<details><summary>Lean definitions</summary>

```lean
phrasebook ReplacementTerms (c : Principal) (manager : String) where
  | "The replaced manager" => Actor.manager manager
  | "undertake further tasks for the company" => fun (actor : Actor) => (.undertakeTasks actor c : Effect)
  | "the office records the replacement" => (Term.neg (.read (Q.hiredManager c manager .retained)) : Cond)

def replacement (c : Principal) (manager : String) : Norm :=
  legal_rule "2.4" "The replaced manager shall not undertake further tasks for the company when the office records the replacement." using ReplacementTerms(c, manager)

phrasebook SuspendAssignmentsTerms (c : Principal) (manager : String) where
  | "The office" => Actor.office
  | "assign new work to the successor" => fun (who : Actor) => (.assignSuccessor who c : Effect)
  | "the office records the replacement" => (.neg (.read (Q.hiredManager c manager .retained)) : Cond)
  | "the successor has been configured" => (.read (Q.succession c manager .successorConfigured) : Cond)

def suspendAssignments (c : Principal) (manager : String) : Norm :=
  legal_rule "2.4" "The office shall not assign new work to the successor when the office records the replacement and it is false that the successor has been configured." using SuspendAssignmentsTerms(c, manager)
```

</details>

### 2.5 Limits of authority

The manager shall not act on the reserved motion when the motion concerns reserved business. The manager shall not impair the authority of the Director.

<details><summary>Lean definitions</summary>

```lean
phrasebook ManagerReservedTerms (c : Principal) (manager : String) (m : Motion c) where
  | "The manager" => Actor.manager manager
  | "act on the reserved motion" => fun (actor : Actor) => (.exercise actor c m : Effect)
  | "the motion concerns reserved business" => (Term.literal (reserved m.business) : Cond)

def managerReserved (c : Principal) (manager : String) (m : Motion c) : Norm :=
  legal_rule "2.5" "The manager shall not act on the reserved motion when the motion concerns reserved business." using ManagerReservedTerms(c, manager, m)

phrasebook ManagerControlTerms (c : Principal) (manager : String) where
  | "The manager" => Actor.manager manager
  | "impair the authority of the Director" => fun (actor : Actor) => (.impairDirector actor c : Effect)

def managerControl (c : Principal) (manager : String) : Norm :=
  legal_rule "2.5" "The manager shall not impair the authority of the Director." using ManagerControlTerms(c, manager)
```

</details>

## III. Administrative agency

### 3.1 Necessity

The task is recognized as requiring a human intermediary when the vendor requires a human contact or the vendor requires a human account holder or code signing lacks an independent nonhuman signer. The member shall not delegate the task to the Administrative Agent when it is false that the task requires a human intermediary.

<details><summary>Lean definitions</summary>

```lean
structure TaskRequirements where
  humanContact : Bool
  humanAccount : Bool
  independentNonhumanSigner : Bool



phrasebook NecessaryIntermediaryTerms (task : Task) (r : TaskRequirements) where
  | "The task" => task
  | "requiring a human intermediary" => fun (actor : Task) => (.necessaryIntermediary actor : Effect)
  | "the vendor requires a human contact" => (Term.literal r.humanContact : Cond)
  | "the vendor requires a human account holder" => (Term.literal r.humanAccount : Cond)
  | "code signing lacks an independent nonhuman signer" => (Term.literal (task == .signCode && !r.independentNonhumanSigner) : Cond)

def necessaryIntermediary (task : Task) (r : TaskRequirements) : Norm :=
  legal_rule "3.1" "The task is recognized as requiring a human intermediary when the vendor requires a human contact or the vendor requires a human account holder or code signing lacks an independent nonhuman signer." using NecessaryIntermediaryTerms(task, r)

phrasebook DelegationLimitTerms (c : Principal) (task : Task) (serial : Nat) (r : TaskRequirements) where
  | "The member" => Actor.memberProcedure
  | "delegate the task to the Administrative Agent" => fun (actor : Actor) => (.exercise actor c ⟨serial, .delegate task⟩ : Effect)
  | "the task requires a human intermediary" => ((necessaryIntermediary task r).condition : Cond)

def delegationLimit (c : Principal) (task : Task) (serial : Nat) (r : TaskRequirements) : Norm :=
  legal_rule "3.1" "The member shall not delegate the task to the Administrative Agent when it is false that the task requires a human intermediary." using DelegationLimitTerms(c, task, serial, r)
```

</details>

### 3.2 Eligible tasks

Eligible assignments comprise service of process, administration of notices, domain administration, email administration, shared drive administration, GitHub organization administration, model access administration and code signing.

<details><summary>Lean definitions</summary>

```lean
phrasebook EligibleTasksTerms where
  | "Eligible assignments" => fun (_ : Task) => True
  | "service of process" => Task.service
  | "administration of notices" => Task.service
  | "domain administration" => Task.domain
  | "email administration" => Task.domain
  | "shared drive administration" => Task.drive
  | "GitHub organization administration" => Task.gitOrg
  | "model access administration" => Task.inference
  | "code signing" => Task.signCode

theorem eligibleTasks :
  legal_fact "Eligible assignments comprise service of process, administration of notices, domain administration, email administration, shared drive administration, GitHub organization administration, model access administration and code signing." using EligibleTasksTerms() := by
    intro task
    cases task <;> unfold EligibleTasksTerms.«Eligible assignments» <;> decide
```

</details>

### 3.3 Individual delegations

The Administrative Agent has power to perform the delegated task for the company when the member has authorized the identified task under the Director procedure.

<details><summary>Lean definitions</summary>

```lean
phrasebook NecessaryTaskTerms (c : Principal) (task : Task) (serial : Nat) where
  | "The Administrative Agent" => administrativeAgent
  | "perform the delegated task for the company" => fun (actor : Entity) => (.actAsAgent actor c ⟨serial, .delegate task⟩ : Effect)
  | "the member has authorized the identified task under the Director procedure" => ((management .launch c ⟨serial, .delegate task⟩).condition : Cond)

def necessaryTask (c : Principal) (task : Task) (serial : Nat) : Norm :=
  legal_rule "3.3" "The Administrative Agent has power to perform the delegated task for the company when the member has authorized the identified task under the Director procedure." using NecessaryTaskTerms(c, task, serial)
```

</details>

### 3.4 Agency instruments

The Operating Company is recognized as a grantor of agency authority when its agency grant to the Administrative Agent has been executed. The Holding Company is recognized as a grantor of agency authority when its agency grant to the Administrative Agent has been executed.

<details><summary>Lean definitions</summary>

```lean
phrasebook AgencyOperatingTerms where
  | "The Operating Company" => Principal.operating
  | "a grantor of agency authority" => fun (actor : Principal) => (.grantor actor : Effect)
  | "its agency grant to the Administrative Agent has been executed" => (executed .agency : Cond)

def agencyOperating : Norm :=
  legal_rule "3.4" "The Operating Company is recognized as a grantor of agency authority when its agency grant to the Administrative Agent has been executed." using AgencyOperatingTerms()

phrasebook AgencyHoldingTerms where
  | "The Holding Company" => Principal.holding
  | "a grantor of agency authority" => fun (actor : Principal) => (.grantor actor : Effect)
  | "its agency grant to the Administrative Agent has been executed" => (executed (.jointAgency .holding) : Cond)

def agencyHolding : Norm :=
  legal_rule "3.4" "The Holding Company is recognized as a grantor of agency authority when its agency grant to the Administrative Agent has been executed." using AgencyHoldingTerms()
```

</details>

## IV. Approval of changes

### 4.1 Approving authority

The Administrative Agent has power to approve the proposed change when the Operating Company launch agreement is in effect and the Director charter has been executed. The designated approver of an office code change is the Administrative Agent. The designated approver of a migration to a successor provider is the Administrative Agent. The designated approver of a change to the role of the Administrative Agent is the Administrative Agent.

<details><summary>Lean definitions</summary>

```lean
def changeApprover (_ : Change) : Actor := administrativeAgent.asActor

phrasebook ApproveChangeTerms (change : Change) where
  | "The Administrative Agent" => changeApprover change
  | "approve the proposed change" => fun (actor : Actor) => (.approve actor change : Effect)
  | "the Operating Company launch agreement is in effect" => (launchAgreement .operating : Cond)
  | "the Director charter has been executed" => (executed .directorCharter : Cond)

def approveChange (change : Change) : Norm :=
  legal_rule "4.1" "The Administrative Agent has power to approve the proposed change when the Operating Company launch agreement is in effect and the Director charter has been executed." using ApproveChangeTerms(change)

phrasebook CodeApproverTerms (id : String) where
  | "The designated approver of an office code change" => changeApprover (.code id)
  | "the Administrative Agent" => administrativeAgent.asActor

theorem codeApprover (id : String) :
  legal_fact "The designated approver of an office code change is the Administrative Agent." using CodeApproverTerms(id) := rfl

phrasebook ProviderApproverTerms (id : String) where
  | "The designated approver of a migration to a successor provider" => changeApprover (.provider id)
  | "the Administrative Agent" => administrativeAgent.asActor

theorem providerApprover (id : String) :
  legal_fact "The designated approver of a migration to a successor provider is the Administrative Agent." using ProviderApproverTerms(id) := rfl

phrasebook RoleApproverTerms (id : String) where
  | "The designated approver of a change to the role of the Administrative Agent" => changeApprover (.ownRole id)
  | "the Administrative Agent" => administrativeAgent.asActor

theorem roleApprover (id : String) :
  legal_fact "The designated approver of a change to the role of the Administrative Agent is the Administrative Agent." using RoleApproverTerms(id) := rfl
```

</details>

### 4.2 Publication period

The change is recognized as effective when the approving authority is established and the Administrative Agent has signed the change and the same change has been public for seventy-two hours.

<details><summary>Lean definitions</summary>

```lean
def timelockMinutes : Nat := 72 * 60

phrasebook EffectiveChangeTerms (change : Change) where
  | "The change" => change
  | "effective" => fun (actor : Change) => (.effective actor : Effect)
  | "the approving authority is established" => ((approveChange change).condition : Cond)
  | "the Administrative Agent has signed the change" => (Term.read (Q.approval change .signedApproval) : Cond)
  | "the same change has been public for seventy-two hours" => (Term.atLeast .clock (.plus (.read (Q.publication change .publishedAt)) (.literal timelockMinutes)) : Cond)

def effectiveChange (change : Change) : Norm :=
  legal_rule "4.2" "The change is recognized as effective when the approving authority is established and the Administrative Agent has signed the change and the same change has been public for seventy-two hours." using EffectiveChangeTerms(change)

def clearedChange (change : Change) : Cond := (effectiveChange change).condition
```

</details>

## V. Trust administration

### 5.1 Settlor powers

The Operating Company has power to amend the trust when the trust instrument has been executed. The Operating Company has power to revoke the trust when the trust instrument has been executed.

<details><summary>Lean definitions</summary>

```lean
phrasebook SettlorTerms where
  | "The Operating Company" => Actor.operating
  | "amend the trust" => fun (actor : Actor) => (.amendTrust actor : Effect)
  | "the trust instrument has been executed" => (executed .trust : Cond)

def settlor : Norm :=
  legal_rule "5.1" "The Operating Company has power to amend the trust when the trust instrument has been executed." using SettlorTerms()

phrasebook RevokeTerms where
  | "The Operating Company" => Actor.operating
  | "revoke the trust" => fun (actor : Actor) => (.revokeTrust actor : Effect)
  | "the trust instrument has been executed" => (executed .trust : Cond)

def revoke : Norm :=
  legal_rule "5.1" "The Operating Company has power to revoke the trust when the trust instrument has been executed." using RevokeTerms()
```

</details>

### 5.2 Trustee succession

The incumbent has power to administer the trust when the trust instrument has been executed and the incumbent holds the office of manager of the Administrative Agent.

<details><summary>Lean definitions</summary>

```lean
phrasebook TrusteeTerms (person : String) where
  | "The incumbent" => person
  | "administer the trust" => fun (actor : String) => (.trustAdministration actor : Effect)
  | "the trust instrument has been executed" => (executed .trust : Cond)
  | "the incumbent holds the office of manager of the Administrative Agent" => (Term.read (Q.incumbency person .agentCompanyManager) : Cond)

def trustee (person : String) : Norm :=
  legal_rule "5.2" "The incumbent has power to administer the trust when the trust instrument has been executed and the incumbent holds the office of manager of the Administrative Agent." using TrusteeTerms(person)
```

</details>

### 5.3 Conflicted payments

The trustee may pay the Administrative Agent when the trust instrument authorizes the conflicted payment. The trustee may pay the Administrative Agent only when the trustee holds office.

<details><summary>Lean definitions</summary>

```lean
/-- Names the person whose incumbency must be established under clause 5.2. -/
structure TrusteeReference where
  person : String

phrasebook TrustNouns (person : String) (payment : Nat) where
  | "the trustee" => TrusteeReference.mk person
  | "the Administrative Agent" => administrativeAgent
  | "the trust instrument" => Instrument.trust
  | "the conflicted payment" => payment

def conflictAuthority (instrument : Instrument) (payment : Nat) : Cond :=
  .named "5.3" s!"{display instrument}, payment {payment}" Issue.payAgent.unresolved

phrasebook TrustVerbs (person : String) (payment : Nat) where
  | "pay" => fun (payer : TrusteeReference) (payee : Entity) =>
      Effect.trustPayment payer.person payee payment
  | "holds office" => fun (holder : TrusteeReference) => (trustee holder.person).condition
  | "authorizes" => conflictAuthority

def instrumentPayment (person : String) (payment : Nat) : Norm :=
  legal_rule "5.3" "The trustee may pay the Administrative Agent when the trust instrument authorizes the conflicted payment." composing TrustNouns with TrustVerbs(person, payment)

def trusteePaymentLimit (person : String) (payment : Nat) : LegalEnglish.Limit Q Effect :=
  legal_limit "5.3" "The trustee may pay the Administrative Agent only when the trustee holds office." composing TrustNouns with TrustVerbs(person, payment)

def payAgent (person : String) (payment : Nat) : Norm :=
  (trusteePaymentLimit person payment).restrict (instrumentPayment person payment) rfl rfl
```

</details>

### 5.4 Trust cash

Trust cash is included in the combined cash valuation.

<details><summary>Lean definitions</summary>

```lean
phrasebook TrustCashIncludedTerms where
  | "Trust cash" => Owner.trust
  | "the combined cash valuation" => cashValuationOwners

theorem trustCashIncluded :
  legal_fact "Trust cash is included in the combined cash valuation." using TrustCashIncludedTerms() := by decide
```

</details>

## VI. Receivership

### 6.1 Halt and delivery

The key holders shall deliver the assets to the named receiver when the halt protocol has been executed and the court has ordered delivery to the named receiver. The key holders shall halt operations when the halt protocol has been executed and the court has ordered delivery to the named receiver.

<details><summary>Lean definitions</summary>

```lean
phrasebook HaltTerms (id : Nat) (receiver : String) where
  | "The key holders" => Actor.keyHolders
  | "deliver the assets to the named receiver" => fun (actor : Actor) => (.deliver actor id receiver : Effect)
  | "the halt protocol has been executed" => (executed .haltProtocol : Cond)
  | "the court has ordered delivery to the named receiver" => (Term.read (Q.order id receiver .haltAndDeliver) : Cond)

def halt (id : Nat) (receiver : String) : Norm :=
  legal_rule "6.1" "The key holders shall deliver the assets to the named receiver when the halt protocol has been executed and the court has ordered delivery to the named receiver." using HaltTerms(id, receiver)

phrasebook StopOperationsTerms (id : Nat) (receiver : String) where
  | "The key holders" => Actor.keyHolders
  | "halt operations" => fun (actor : Actor) => (.stop actor id receiver : Effect)
  | "the halt protocol has been executed" => (executed .haltProtocol : Cond)
  | "the court has ordered delivery to the named receiver" => (Term.read (Q.order id receiver .haltAndDeliver) : Cond)

def stopOperations (id : Nat) (receiver : String) : Norm :=
  legal_rule "6.1" "The key holders shall halt operations when the halt protocol has been executed and the court has ordered delivery to the named receiver." using StopOperationsTerms(id, receiver)
```

</details>

### 6.2 Release of assets

The key holders may release the assets to the named receiver when the halt order applies and the court has directed release to that receiver.

<details><summary>Lean definitions</summary>

```lean
phrasebook ReleaseTerms (id : Nat) (receiver : String) where
  | "The key holders" => Actor.keyHolders
  | "release the assets to the named receiver" => fun (actor : Actor) => (.release actor id receiver : Effect)
  | "the halt order applies" => ((halt id receiver).condition : Cond)
  | "the court has directed release to that receiver" => (Term.read (Q.order id receiver .release) : Cond)

def release (id : Nat) (receiver : String) : Norm :=
  legal_rule "6.2" "The key holders may release the assets to the named receiver when the halt order applies and the court has directed release to that receiver." using ReleaseTerms(id, receiver)
```

</details>

### 6.3 Private records

The key holders shall preserve the private-record keys. The key holders may disclose the requested record to the named receiver when the halt order applies and the request identifies that record for that receiver under that order.

<details><summary>Lean definitions</summary>

```lean
phrasebook PreserveKeysTerms where
  | "The key holders" => Actor.keyHolders
  | "preserve the private-record keys" => fun (actor : Actor) => (.preserveKeys actor : Effect)

def preserveKeys : Norm :=
  legal_rule "6.3" "The key holders shall preserve the private-record keys." using PreserveKeysTerms()

phrasebook PrivateRecordTerms (id request : Nat) (receiver record : String) where
  | "The key holders" => Actor.keyHolders
  | "disclose the requested record to the named receiver" => fun (actor : Actor) => (.disclose actor id request receiver record : Effect)
  | "the halt order applies" => ((halt id receiver).condition : Cond)
  | "the request identifies that record for that receiver under that order" => (Term.read (Q.access id request receiver record .recordRequested) : Cond)

def privateRecord (id request : Nat) (receiver record : String) : Norm :=
  legal_rule "6.3" "The key holders may disclose the requested record to the named receiver when the halt order applies and the request identifies that record for that receiver under that order." using PrivateRecordTerms(id, request, receiver, record)
```

</details>

## VII. Continuing duties

### 7.1 Customer obligations

The Operating Company shall issue the certificate as a signed company log entry when the customer has paid for the certificate. The Operating Company shall fulfill the order through the print provider when the customer has paid for the print order. The Operating Company shall refund the order when the order has failed. The Operating Company shall keep the customer data confidential when the company holds the customer data. The Operating Company shall delete the customer data when the company has received a deletion request and the deletion terms have been settled.

<details><summary>Lean definitions</summary>

```lean
phrasebook CertificateDutyTerms (id : Nat) where
  | "The Operating Company" => Entity.operating
  | "issue the certificate as a signed company log entry" => fun (actor : Entity) => (.perform actor (.certificate id) : Effect)
  | "the customer has paid for the certificate" => (Term.read (Q.sale id .certificatePaid) : Cond)

def certificateDuty (id : Nat) : Norm :=
  legal_rule "7.1" "The Operating Company shall issue the certificate as a signed company log entry when the customer has paid for the certificate." using CertificateDutyTerms(id)

phrasebook PrintDutyTerms (id : Nat) where
  | "The Operating Company" => Entity.operating
  | "fulfill the order through the print provider" => fun (actor : Entity) => (.perform actor (.print id) : Effect)
  | "the customer has paid for the print order" => (Term.read (Q.sale id .printPaid) : Cond)

def printDuty (id : Nat) : Norm :=
  legal_rule "7.1" "The Operating Company shall fulfill the order through the print provider when the customer has paid for the print order." using PrintDutyTerms(id)

phrasebook RefundDutyTerms (id : Nat) where
  | "The Operating Company" => Entity.operating
  | "refund the order" => fun (actor : Entity) => (.perform actor (.refund id) : Effect)
  | "the order has failed" => (Term.read (Q.sale id .orderFailed) : Cond)

def refundDuty (id : Nat) : Norm :=
  legal_rule "7.1" "The Operating Company shall refund the order when the order has failed." using RefundDutyTerms(id)

phrasebook PrivacyDutyTerms (id : Nat) where
  | "The Operating Company" => Entity.operating
  | "keep the customer data confidential" => fun (actor : Entity) => (.perform actor (.privacy id) : Effect)
  | "the company holds the customer data" => (Term.read (Q.customerData id .held) : Cond)

def privacyDuty (id : Nat) : Norm :=
  legal_rule "7.1" "The Operating Company shall keep the customer data confidential when the company holds the customer data." using PrivacyDutyTerms(id)

phrasebook DeletionDutyTerms (id : Nat) where
  | "The Operating Company" => Entity.operating
  | "delete the customer data" => fun (actor : Entity) => (.perform actor (.deletion id) : Effect)
  | "the company has received a deletion request" => (Term.read (Q.deletionRequest id .received) : Cond)
  | "the deletion terms have been settled" => (Issue.deletion.unresolved : Cond)

def deletionDuty (id : Nat) : Norm :=
  legal_rule "7.1" "The Operating Company shall delete the customer data when the company has received a deletion request and the deletion terms have been settled." using DeletionDutyTerms(id)
```

</details>

### 7.2 Annual obligations

The Holding Company shall pay the annual Delaware tax for the entity when the annual tax is due for the entity. The Administrative Agent shall renew the registered agent for the entity when the renewal is due for the entity.

<details><summary>Lean definitions</summary>

```lean
phrasebook AnnualTaxDutyTerms (e : Entity) (year : Nat) where
  | "The Holding Company" => Entity.holding
  | "pay the annual Delaware tax for the entity" => fun (actor : Entity) => (.perform actor (.annualTax e year) : Effect)
  | "the annual tax is due for the entity" => (Term.read (Q.calendar e year .annualTaxDue) : Cond)

def annualTaxDuty (e : Entity) (year : Nat) : Norm :=
  legal_rule "7.2" "The Holding Company shall pay the annual Delaware tax for the entity when the annual tax is due for the entity." using AnnualTaxDutyTerms(e, year)

phrasebook RenewalDutyTerms (e : Entity) (year : Nat) where
  | "The Administrative Agent" => administrativeAgent
  | "renew the registered agent for the entity" => fun (actor : Entity) => (.perform actor (.renewal e year) : Effect)
  | "the renewal is due for the entity" => (Term.read (Q.calendar e year .agentRenewalDue) : Cond)

def renewalDuty (e : Entity) (year : Nat) : Norm :=
  legal_rule "7.2" "The Administrative Agent shall renew the registered agent for the entity when the renewal is due for the entity." using RenewalDutyTerms(e, year)

def duty : Obligation → Norm
  | .certificate id => certificateDuty id
  | .print id => printDuty id
  | .refund id => refundDuty id
  | .privacy id => privacyDuty id
  | .deletion id => deletionDuty id
  | .annualTax e year => annualTaxDuty e year
  | .renewal e year => renewalDuty e year
```

</details>

### 7.3 Discharge

The obligation is recognized as discharged by performance when performance of that obligation is on record. The effect of a halt on outstanding duties is continuation of the same duties.

<details><summary>Lean definitions</summary>

```lean
phrasebook DischargeTerms (d : Obligation) where
  | "The obligation" => d
  | "discharged by performance" => fun (actor : Obligation) => (.discharged actor : Effect)
  | "performance of that obligation is on record" => (Term.read (Q.performance d .performed) : Cond)

def discharge (d : Obligation) : Norm :=
  legal_rule "7.3" "The obligation is recognized as discharged by performance when performance of that obligation is on record." using DischargeTerms(d)

def DutyHistory (b : Book) (v : View Unit) :=
  Workflow (fun d => Established b v (duty d).condition)
    (fun d r => r = .discharged ∧ Established b v (discharge d).condition)
    (fun _ _ => False)

def dutiesAfterHalt (ds : List Obligation) := ds

def preserveAfterHalt (b : Book) (v : View Unit) (ds : List Obligation) :
    DutyHistory b v ds (dutiesAfterHalt ds) := .unchanged ds

phrasebook HaltDischargeTerms where
  | "The effect of a halt on outstanding duties" => dutiesAfterHalt
  | "continuation of the same duties" => id (α := List Obligation)

theorem haltDischarge :
  legal_fact "The effect of a halt on outstanding duties is continuation of the same duties." using HaltDischargeTerms() := rfl
```

</details>

## VIII. Property and distributions

### 8.1 Title to assets

The recorded owner of an order address is the Operating Company. The recorded owner of the operating wallet is the Operating Company. The recorded owner of the holding wallet is the Holding Company. The recorded owner of the administrative dollar account is the Administrative Agent. The recorded owner of the trust account is the trust. The recorded owner of the office treasury is undetermined. The recorded owner of the overflow wallet is undetermined. The recorded owner of the gas reserve is undetermined.

<details><summary>Lean definitions</summary>

```lean
def scheduledOwner : Asset → Option Owner
  | .orderAddress _ | .operatingWallet => some (.entity .operating)
  | .holdingWallet => some (.entity .holding)
  | .agentCompanyUSD => some (.entity administrativeAgent)
  | .trustUSD => some .trust
  | .treasury | .overflow | .gas => none

phrasebook OrderTitleTerms (id : Nat) where
  | "The recorded owner of an order address" => scheduledOwner (.orderAddress id)
  | "the Operating Company" => (some (.entity .operating) : Option Owner)

theorem orderTitle (id : Nat) :
  legal_fact "The recorded owner of an order address is the Operating Company." using OrderTitleTerms(id) := rfl

phrasebook OperatingTitleTerms where
  | "The recorded owner of the operating wallet" => scheduledOwner .operatingWallet
  | "the Operating Company" => (some (.entity .operating) : Option Owner)

theorem operatingTitle :
  legal_fact "The recorded owner of the operating wallet is the Operating Company." using OperatingTitleTerms() := rfl

phrasebook HoldingTitleTerms where
  | "The recorded owner of the holding wallet" => scheduledOwner .holdingWallet
  | "the Holding Company" => (some (.entity .holding) : Option Owner)

theorem holdingTitle :
  legal_fact "The recorded owner of the holding wallet is the Holding Company." using HoldingTitleTerms() := rfl

phrasebook AgentTitleTerms where
  | "The recorded owner of the administrative dollar account" => scheduledOwner .agentCompanyUSD
  | "the Administrative Agent" => (some (.entity administrativeAgent) : Option Owner)

theorem agentTitle :
  legal_fact "The recorded owner of the administrative dollar account is the Administrative Agent." using AgentTitleTerms() := rfl

phrasebook TrustTitleTerms where
  | "The recorded owner of the trust account" => scheduledOwner .trustUSD
  | "the trust" => (some .trust : Option Owner)

theorem trustTitle :
  legal_fact "The recorded owner of the trust account is the trust." using TrustTitleTerms() := rfl

phrasebook TreasuryTitleTerms where
  | "The recorded owner of the office treasury" => scheduledOwner .treasury
  | "undetermined" => (none : Option Owner)

theorem treasuryTitle :
  legal_fact "The recorded owner of the office treasury is undetermined." using TreasuryTitleTerms() := rfl

phrasebook OverflowTitleTerms where
  | "The recorded owner of the overflow wallet" => scheduledOwner .overflow
  | "undetermined" => (none : Option Owner)

theorem overflowTitle :
  legal_fact "The recorded owner of the overflow wallet is undetermined." using OverflowTitleTerms() := rfl

phrasebook GasTitleTerms where
  | "The recorded owner of the gas reserve" => scheduledOwner .gas
  | "undetermined" => (none : Option Owner)

theorem gasTitle :
  legal_fact "The recorded owner of the gas reserve is undetermined." using GasTitleTerms() := rfl
```

</details>

### 8.2 Charitable overflow

The distribution threshold is two hundred fifty thousand dollars. The combined valuation is office-valued crypto plus bank-reported cash. The excess is recognized as payable to GiveDirectly through Endaoment when combined holdings exceed the distribution threshold. The member shall not amend the charitable overflow rule.

<details><summary>Lean definitions</summary>

```lean
def overflowThresholdCents : Nat := 25000000

phrasebook HoldingsCentsTerms (snapshot : Nat) where
  | "office-valued crypto" => (.read (Q.cryptoHoldings snapshot .usdCents) : Term Q (.quantity .cents))
  | "bank-reported cash" => (.read (Q.cashHoldings snapshot .usdCents) : Term Q (.quantity .cents))

def holdingsCents (snapshot : Nat) : Term Q (.quantity .cents) :=
  legal_quantity "office-valued crypto plus bank-reported cash" using HoldingsCentsTerms(snapshot)

phrasebook OverflowTriggeredTerms (snapshot : Nat) where
  | "combined holdings" => holdingsCents snapshot
  | "the distribution threshold" => (.literal overflowThresholdCents : Term Q (.quantity .cents))

def overflowTriggered (snapshot : Nat) : Cond :=
  legal_condition "combined holdings exceed the distribution threshold" using OverflowTriggeredTerms(snapshot)

phrasebook OverflowCentsTerms (snapshot : Nat) where
  | "combined holdings" => holdingsCents snapshot
  | "the distribution threshold" => (.literal overflowThresholdCents : Term Q (.quantity .cents))

def overflowCents (snapshot : Nat) : Term Q (.quantity .cents) :=
  legal_quantity "combined holdings minus the distribution threshold" using OverflowCentsTerms(snapshot)

phrasebook ThresholdAmountTerms where
  | "The distribution threshold" => overflowThresholdCents
  | "two hundred fifty thousand dollars" => 250_000 * 100

theorem thresholdAmount :
  legal_fact "The distribution threshold is two hundred fifty thousand dollars." using ThresholdAmountTerms() := rfl

phrasebook ValuationSourcesTerms (snapshot : Nat) where
  | "The combined valuation" => holdingsCents snapshot
  | "office-valued crypto" => (.read (Q.cryptoHoldings snapshot .usdCents) : Term Q (.quantity .cents))
  | "bank-reported cash" => (.read (Q.cashHoldings snapshot .usdCents) : Term Q (.quantity .cents))

theorem valuationSources (snapshot : Nat) :
  legal_fact "The combined valuation is office-valued crypto plus bank-reported cash." using ValuationSourcesTerms(snapshot) := rfl

def allocationAmount : Effect → Option (Term Q (.quantity .cents))
  | .allocation _ _ (.forSnapshot valuation) => some (overflowCents valuation)
  | _ => none

phrasebook OverflowAllocationTerms (snapshot : Nat) where
  | "The excess" => ValuationExcess.forSnapshot snapshot
  | "payable to GiveDirectly through Endaoment" => fun (excess : ValuationExcess) => (.allocation "27-1661997" "Endaoment" excess : Effect)
  | "combined holdings" => holdingsCents snapshot
  | "the distribution threshold" => (.literal overflowThresholdCents : Term Q (.quantity .cents))

def overflowAllocation (snapshot : Nat) : Norm :=
  legal_rule "8.2" "The excess is recognized as payable to GiveDirectly through Endaoment when combined holdings exceed the distribution threshold." using OverflowAllocationTerms(snapshot)

phrasebook EntrenchmentTerms where
  | "The member" => Actor.memberProcedure
  | "amend the charitable overflow rule" => fun (actor : Actor) => (.amendOverflow actor : Effect)

def entrenchment : Norm :=
  legal_rule "8.2" "The member shall not amend the charitable overflow rule." using EntrenchmentTerms()
```

</details>

### 8.3 Distribution

The office may distribute the excess under this article only when combined holdings exceed the distribution threshold and title to the holdings has been settled.

<details><summary>Lean definitions</summary>

```lean
phrasebook OverflowDistributionTerms (snapshot : Nat) where
  | "The office" => Actor.office
  | "distribute the excess under this article" => fun (actor : Actor) => (.distribute actor snapshot : Effect)
  | "combined holdings" => holdingsCents snapshot
  | "the distribution threshold" => (.literal overflowThresholdCents : Term Q (.quantity .cents))
  | "title to the holdings has been settled" => (Issue.treasuryTitle.unresolved : Cond)

def distributionLimit (snapshot : Nat) : LegalEnglish.Limit Q Effect :=
  legal_limit "8.3" "The office may distribute the excess under this article only when combined holdings exceed the distribution threshold and title to the holdings has been settled." using OverflowDistributionTerms(snapshot)

def distributableOverflow (snapshot : Nat) : Cond := (distributionLimit snapshot).required
```

</details>

## IX. Representation and public acts

### 9.1 Representation of the Administrative Agent

The Founding Member has power to bind the Administrative Agent when the Administrative Agent has executed its operating agreement.

<details><summary>Lean definitions</summary>

```lean
phrasebook BindAgentTerms where
  | "The Founding Member" => Actor.founder
  | "bind the Administrative Agent" => fun (actor : Actor) => (.bindAgent actor : Effect)
  | "the Administrative Agent has executed its operating agreement" => (executed .agentCompanyAgreement : Cond)

def bindAgent : Norm :=
  legal_rule "9.1" "The Founding Member has power to bind the Administrative Agent when the Administrative Agent has executed its operating agreement." using BindAgentTerms()
```

</details>

### 9.2 Federal designations

The Founding Member is recognized as the responsible party for the entity when that entity has executed its federal designation.

<details><summary>Lean definitions</summary>

```lean
phrasebook EinPartyTerms (e : Entity) where
  | "The Founding Member" => Actor.founder
  | "the responsible party for the entity" => fun (actor : Actor) => (.einParty actor e : Effect)
  | "that entity has executed its federal designation" => (executed (.federalDesignation e) : Cond)

def einParty (e : Entity) : Norm :=
  legal_rule "9.2" "The Founding Member is recognized as the responsible party for the entity when that entity has executed its federal designation." using EinPartyTerms(e)
```

</details>

### 9.3 Public acts

The Court of Chancery is recognized as the source of the dissolution decree when the decree has been entered for the entity. The Attorney General is recognized as the source of the certificate cancellation when the cancellation has been entered for the entity.

<details><summary>Lean definitions</summary>

```lean
phrasebook JudicialDecreeTerms (id : Nat) (c : Entity) where
  | "The Court of Chancery" => Actor.chancery
  | "the source of the dissolution decree" => fun (actor : Actor) => (.judicialDecree actor id c : Effect)
  | "the decree has been entered for the entity" => (Term.read (Q.publicAct id c .decreeEntered) : Cond)

def judicialDecree (id : Nat) (c : Entity) : Norm :=
  legal_rule "9.3" "The Court of Chancery is recognized as the source of the dissolution decree when the decree has been entered for the entity." using JudicialDecreeTerms(id, c)

phrasebook CancellationTerms (id : Nat) (c : Entity) where
  | "The Attorney General" => Actor.attorneyGeneral
  | "the source of the certificate cancellation" => fun (actor : Actor) => (.cancelCertificate actor id c : Effect)
  | "the cancellation has been entered for the entity" => (Term.read (Q.publicAct id c .cancellationEntered) : Cond)

def cancellation (id : Nat) (c : Entity) : Norm :=
  legal_rule "9.3" "The Attorney General is recognized as the source of the certificate cancellation when the cancellation has been entered for the entity." using CancellationTerms(id, c)
```

</details>
