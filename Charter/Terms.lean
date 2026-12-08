import Law.Core.Drafting
import Law.Core.RecordBook
namespace Charter
open Legislation

inductive Principal | creator | spirit deriving Repr, DecidableEq
inductive Entity | creator | spirit | word deriving Repr, DecidableEq
inductive Edition | current | launch deriving Repr, DecidableEq
inductive Actor | rachel | creator | spirit | word | memberProcedure | director | keyHolders | chancery
  | attorneyGeneral | receiver (name : String) deriving Repr, DecidableEq
inductive Task | service | domain | drive | gitOrg | inference | signCode deriving Repr, DecidableEq
inductive Business (c : Principal)
  | bind | amendAgreement | dissolve | delegate (task : Task)
  | transferInterest (creatorOnly : c = .creator)
  | retainManager (manager : String) | replaceManager (manager : String) | appointSuccessor (manager : String)
  deriving Repr, DecidableEq
structure Motion (c : Principal) where
  serial : Nat
  business : Business c
  deriving Repr, DecidableEq
inductive Change | code (digest : String) | provider (migration : String) | ownRole (digest : String)
  deriving Repr, DecidableEq
inductive Instrument | agreement (c : Principal) (edition : Edition) | directorCharter | agency
  | recognition (c : Principal) | jointAgency (c : Principal) | wordAgreement | trust | haltProtocol | federalDesignation | externalOrder (caseId : Nat) deriving Repr, DecidableEq
inductive Issuer | custodian (i : Instrument) | office | director | word | court | vendor | customer
  | merchant | agent | managerRegister deriving Repr, DecidableEq
inductive Obligation | certificate (order : Nat) | print (order : Nat) | refund (order : Nat)
  | privacy (customer : Nat) | deletion (request : Nat) | annualTax (entity : Entity) (year : Nat)
  | renewal (entity : Entity) (year : Nat) deriving Repr, DecidableEq

def performanceIssuer : Obligation → Issuer
  | .annualTax .. | .renewal .. => .agent
  | _ => .merchant

inductive Asset | orderAddress (order : Nat) | treasury | overflow | creatorWallet | spiritWallet
  | trustUSD | wordUSD | gas deriving Repr, DecidableEq
inductive Owner | entity (e : Entity) | trust deriving Repr, DecidableEq

evidence_vocabulary Q withIssuer Issuer where
  | treasurySnapshot (id : Nat) fields [usdCents] returns (.quantity .cents) issuedBy .office citing "VIII"
  | instrument (i : Instrument) fields [executedText] returns .truth issuedBy (.custodian i) citing "I"
  | handover fields [signedTransferDelivered] returns .truth issuedBy (.custodian (.agreement .creator .current)) citing "I"
  | signature (c : Principal) (m : Motion c) fields [officeSignedRecord] returns .truth issuedBy .office citing "II"
  | decision (c : Principal) (m : Motion c) fields [directorResolved] returns .truth issuedBy .director citing "II"
  | approval (change : Change) fields [signedApproval] returns .truth issuedBy .word citing "IV"
  | publication (change : Change) fields [publishedAt] returns (.quantity .minutes) issuedBy .office citing "IV"
  | delay fields [windowLength] returns (.quantity .minutes) issuedBy (.custodian .agency) citing "IV"
  | incumbency (person : String) fields [wordManager] returns .truth issuedBy .managerRegister citing "V"
  | publicAct (id : Nat) (c : Entity) fields [decreeEntered, cancellationEntered] returns .truth issuedBy (.custodian (.externalOrder id)) citing "IX"
  | order (id : Nat) (receiver : String) fields [haltAndDeliver, release] returns .truth issuedBy .court citing "VI"
  | access (id request : Nat) (receiver record : String) fields [recordRequested] returns .truth issuedBy .court citing "VI"
  | sale (id : Nat) fields [certificatePaid, printPaid, orderFailed] returns .truth issuedBy .merchant citing "VII"
  | customerData (id : Nat) fields [held] returns .truth issuedBy .merchant citing "VII"
  | deletionRequest (id : Nat) fields [received] returns .truth issuedBy .customer citing "VII"
  | calendar (c : Entity) (year : Nat) fields [annualTaxDue, agentRenewalDue] returns .truth issuedBy .agent citing "VII"
  | performance (d : Obligation) fields [performed] returns .truth issuedBy (performanceIssuer d) citing "VII"

abbrev Cond := Formula Q
abbrev Book := RecordBook Q Unit
def executed (i : Instrument) : Cond := Term.read (Q.instrument i .executedText)
inductive Effect
  | exercise (who : Actor) (c : Principal) (m : Motion c)
  | wordActs (c : Principal) (m : Motion c)
  | approve (who : Actor) (change : Change)
  | bindWord (who : Actor) | einParty (who : Actor)
  | judicialDecree (who : Actor) (caseId : Nat) (c : Entity) | cancelCertificate (who : Actor) (caseId : Nat) (c : Entity)
  | trustAdministration (person : String) | amendTrust (settlor : Actor) | payWord (payment : Nat)
  | deliver (holder : Actor) (order : Nat) (receiver : String) | release (authority : Actor) (order : Nat) (receiver : String)
  | disclose (holder : Actor) (order request : Nat) (receiver record : String)
  | perform (debtor : Entity) (d : Obligation)
  deriving Repr, DecidableEq
abbrev Norm := Rule Q Effect
end Charter
