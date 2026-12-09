import Charter.Terms
import Law.Modules.AAF
namespace Charter.Renewal
open Legislation
inductive Party | company (c : Principal) | agentCompany | registry | registrar | reviewer | court
  deriving Repr, DecidableEq
inductive Capacity | principal | agent | directory deriving Repr, DecidableEq
inductive Medium | credential (id challenge : Nat) | letter (number : Nat) deriving Repr, DecidableEq
structure Renewal where
  company : Principal
  domain : String
  order : Nat
  deriving Repr, DecidableEq
structure Transaction where
  renewal : Renewal
  vendor : Party
  medium : Medium
  actedAt : Moment
  statusAsOf : Moment
  deriving Repr, DecidableEq
inductive Claim | agentCompanyMayRenew (r : Renewal) | agentCompanyMayNotRenew (r : Renewal)
  deriving Repr, DecidableEq
abbrev Statement := Assertion Party Capacity Medium Claim
abbrev Presentation := AAF.Presentation Party Party Renewal
abbrev Credential := AAF.Credential Party
abbrev Registration := AAF.Registration Party Principal Actor
structure Request where
  credential : Credential
  principal : Principal
  caseNumber : Nat
  recipient : Party
  deriving Repr, DecidableEq

evidence_vocabulary Input withIssuer Party where
  | assertion (s : Statement) fields [uttered] returns .truth issuedBy s.speaker citing "Attributed statements"
  | grant (r : Renewal) fields [agentCompanyDesignated] returns .truth issuedBy (.company r.company) citing "Renewal mandate"
  | mandateEnd (r : Renewal) fields [effectiveMinute] returns (.quantity .minutes) issuedBy (.company r.company) citing "Signed expiry or superseding withdrawal"
  | status (p : Presentation) fields [signatureVerified, holderProofVerified] returns .truth issuedBy p.verifier citing "AAF presentation"
  | snapshot (k : Credential) (asOf : Moment) fields [registrationActive, authorityClaimActive] returns .truth issuedBy k.directory citing "Published status"
  | snapshotDate (k : Credential) fields [asOf] returns (.quantity .minutes) issuedBy k.directory citing "Published status"
  | validity (k : Credential) fields [expires] returns (.quantity .minutes) issuedBy k.directory citing "Issued credential"
  | policy (d : Party) fields [statusMaximumAge] returns (.quantity .minutes) issuedBy d citing "Directory practice"
  | letter (t : Transaction) fields [signatureVerified] returns .truth issuedBy t.vendor citing "Signed letter"
  | conduct (t : Transaction) fields [completedInReliance] returns .truth issuedBy t.vendor citing "Counterparty record"
  | instrument (c : Principal) fields [relianceClauseEffective] returns .truth issuedBy (.company c) citing "Illustrative counterparty agreement"
  | registrationClause (c : Principal) fields [memberMayRegisterOffice] returns .truth issuedBy (.company c) citing "Illustrative registration clause"
  | proofing (d : Party) (c : Principal) fields [entityProofed] returns .truth issuedBy d citing "Directory proofing record"
  | registrationInstruction (r : Registration) fields [memberRequestAuthenticated] returns .truth issuedBy r.directory citing "Directory authentication"
  | enrollment (c : Principal) (k : Credential) fields [memberInstructed, memberWithdrew] returns .truth issuedBy (.company c) citing "Registration instruction"
  | escrow (r : Request) fields [principalMappingRetained] returns .truth issuedBy r.credential.directory citing "Escrow mapping"
  | process (d : Party) fields [courtOrderProcessPublished] returns .truth issuedBy d citing "Directory practices"
  | disclosure (r : Request) fields [orderIssued] returns .truth issuedBy .court citing "Disclosure order"

instance : Reports Input Party Capacity Medium Claim where
  issuer := id
  occurred s := ⟨.assertion s .uttered, rfl, rfl⟩
abbrev Condition := Formula Input
def mandate (r : Renewal) : Condition :=
  Term.read (Input.grant r .agentCompanyDesignated) AND .less .clock (.read (Input.mandateEnd r .effectiveMinute))
def verification (asOf : Moment) : AAF.Verification Input Presentation where
  directorySignature p := .read (Input.status p .signatureVerified)
  holderProof p := .read (Input.status p .holderProofVerified)
  activeInSnapshot p :=
    Term.equal (.read (Input.snapshotDate p.credential .asOf)) (.literal asOf.minute) AND
    Term.read (Input.snapshot p.credential asOf .registrationActive) AND
    Term.read (Input.snapshot p.credential asOf .authorityClaimActive)
  snapshotTime p := .read (Input.snapshotDate p.credential .asOf)
  maximumAge p := .read (Input.policy p.credential.directory .statusMaximumAge)
  expires p := .read (Input.validity p.credential .expires)

def asserted (t : Transaction) : Condition :=
  says (⟨.company t.renewal.company, .principal, t.medium, .agentCompanyMayRenew t.renewal⟩ : Statement)
def presented (t : Transaction) : Condition :=
  asserted t AND (match t.medium with
    | .letter _ => .read (Input.letter t .signatureVerified)
    | .credential id nonce => AAF.verifies (verification t.statusAsOf) ⟨⟨.registry,id⟩,t.vendor,t.renewal,nonce⟩)

inductive Effect | binds (c : Principal) (order : Renewal) deriving Repr, DecidableEq

def bindsThroughReliance : RelianceRule Input Transaction Party Effect where
  citation := "Illustrative counterparty agreement § R"
  applicable t := .read (Input.instrument t.renewal.company .relianceClauseEffective)
  presented := presented
  acted t := .read (Input.conduct t .completedInReliance)
  counterparty := Transaction.vendor
  time := Transaction.actedAt
  effect t := .binds t.renewal.company t.renewal

def enrollmentInstruction (c : Principal) (k : Credential) (action : EnrollmentField) : Condition :=
  Term.read (Input.registrationClause c .memberMayRegisterOffice) AND Term.read (Input.enrollment c k action)

def mayRegister := AAF.mayRegister
  (fun r : Registration => Term.read (Input.proofing r.directory r.principal .entityProofed))
  (fun r => Term.read (Input.registrationInstruction r .memberRequestAuthenticated))
  (fun r => Term.read (Input.registrationClause r.principal .memberMayRegisterOffice) AND
    .literal (decide (r.agent = .memberProcedure)))

def identify : Request → Condition := AAF.mayIdentify (fun r : Request => Term.read (Input.process r.credential.directory .courtOrderProcessPublished))
  (fun r => Term.read (Input.disclosure r .orderIssued)) (fun r => Term.read (Input.escrow r .principalMappingRetained))
end Charter.Renewal
