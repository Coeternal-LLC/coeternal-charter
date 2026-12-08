import Charter.Terms
namespace Charter
open Legislation

/- Drafting choices without a competent decider in the diagnostic. Expose them
as named holes so an empty record cannot silently decide any one of them. -/
inductive Issue | reservedMatters | reviewCadence | auditor | recipient | adjustThreshold | trustParity
  | courtQuestion | dissolution | deletion | necessity | payWord | shutdownPlan
  | signatureBasis | creatorAgency | trusteeIdentity | treasuryTitle | vendorTransfer | taxTreatment
  deriving Repr, DecidableEq
def Issue.text : Issue → String
  | .reservedMatters => "Which matters are reserved to the Director?"
  | .reviewCadence => "When must review occur, and what does the Director see?"
  | .auditor => "Who chooses the auditor, and which records may it read?"
  | .recipient => "Who receives excess funds and on what ownership terms?"
  | .adjustThreshold => "Does the USD 10,000 threshold adjust?"
  | .trustParity => "What matching overflow rule applies to the USD trust?"
  | .courtQuestion => "Which question is Word to present to Chancery?"
  | .dissolution => "Which earlier dissolution grounds carry over?"
  | .deletion => "Who may decide whether to honor a deletion request?"
  | .necessity => "Who may decide this task must go to Word?"
  | .payWord => "What rule governs payments where the trustee's manager role benefits Word?"
  | .shutdownPlan => "Who will fulfill open orders, refunds, tax and renewals after halt?"
  | .signatureBasis => "What instrument recognizes these signed records as member writings?"
  | .creatorAgency => "What instrument supplies Creator's side of the Word agency?"
  | .trusteeIdentity => "Does the trust appoint the manager personally or Word acting by its manager?"
  | .treasuryTitle => "Who owns the treasury, gas and overflow holdings?"
  | .vendorTransfer => "Which planned vendor account transfers have occurred?"
  | .taxTreatment => "What supports the circular EIN and tax arrangement?"
def issues : List Issue := [.reservedMatters,.reviewCadence,.auditor,.recipient,.adjustThreshold,
  .trustParity,.courtQuestion,.dissolution,.deletion,.necessity,.payWord,.shutdownPlan,.signatureBasis,
  .creatorAgency,.trusteeIdentity,.treasuryTitle,.vendorTransfer,.taxTreatment]
def Issue.unresolved (i : Issue) : Cond := .gap "Drafting docket" i.text
end Charter
