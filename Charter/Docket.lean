import Charter.Terms
namespace Charter
open Legislation

/- Drafting choices without a competent decider in the diagnostic. Expose them
as named holes so an empty record cannot silently decide any one of them. -/
inductive Issue | reservedMatters | reviewCadence | auditor
  | courtQuestion | dissolution | deletion | necessity | payAgent | shutdownPlan
  | signatureBasis | recovery | holdingAgency | trusteeIdentity | treasuryTitle | vendorTransfer | taxTreatment
  deriving Repr, DecidableEq
def Issue.text : Issue → String
  | .reservedMatters => "Beyond Article II, which matters are reserved to the Director, and where does the ordinary course end?"
  | .reviewCadence => "When must review occur, and what does the Director see?"
  | .auditor => "Who chooses the auditor, and which records may it read?"
  | .courtQuestion => "Which question is Administrative Agent to present to Chancery?"
  | .dissolution => "Which earlier dissolution grounds carry over?"
  | .deletion => "Who may decide whether to honor a deletion request?"
  | .necessity => "Who may decide this task must go to Administrative Agent?"
  | .payAgent => "What rule governs payments where the trustee's manager role benefits Administrative Agent?"
  | .shutdownPlan => "Who will fulfill open orders, refunds, tax and renewals after halt?"
  | .recovery => "How can the companies resume after a receivership ends?"
  | .signatureBasis => "What instrument recognizes these signed records as member writings?"
  | .holdingAgency => "What instrument supplies Holding Company's side of the Administrative Agent agency?"
  | .trusteeIdentity => "Does the trust appoint the manager personally or Administrative Agent acting by its manager?"
  | .treasuryTitle => "Who owns the treasury, gas and overflow holdings?"
  | .vendorTransfer => "Which planned vendor account transfers have occurred?"
  | .taxTreatment => "What supports the circular EIN and tax arrangement?"
def issues : List Issue := [.reservedMatters,.reviewCadence,.auditor,
  .courtQuestion,.dissolution,.deletion,.necessity,.payAgent,.shutdownPlan,.signatureBasis,.recovery,
  .holdingAgency,.trusteeIdentity,.treasuryTitle,.vendorTransfer,.taxTreatment]
def Issue.unresolved (i : Issue) : Cond := .gap "Drafting docket" i.text
end Charter
