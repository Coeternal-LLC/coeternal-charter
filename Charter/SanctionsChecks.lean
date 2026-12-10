import Charter.Sanctions
import Charter.ExampleEvidence
namespace Charter.Sanctions.Checks
open Legislation Charter Charter.Fixtures Charter.Sanctions

/- A listed buyer pays for print order 7 and the order then fails. The office
holds the funds. A court later orders the assets delivered to receiver R. -/
def heldOrder : List (Entry Q Unit) := [
  observation (.screening 7 .fromListedPerson) true "office screening, order 7",
  observation (.screening 7 .held) true "office hold, order 7",
  observation (.sale 7 .printPaid) true "merchant record, order 7",
  observation (.sale 7 .certificatePaid) true "merchant record, order 7",
  observation (.sale 7 .orderFailed) true "merchant record, order 7",
  adopted .haltProtocol,
  observation (.order 1 "R" .haltAndDeliver) true "court order 1",
  observation (.license 7 .authorizesRelease) false "no OFAC license on file"]

def established (n : Norm) (rows : List (Entry Q Unit)) (v : View Unit := view) : Option Bool :=
  n.condition.eval (records rows) v

/-- Pairs that govern the same real act with opposite force. -/
def clashes : List (String × Norm × Norm) := [
  ("7.1 print duty vs S4.2", printDuty 7, noFulfillment .operating 7),
  ("7.1 certificate duty vs S4.2", certificateDuty 7, noFulfillment .operating 7),
  ("7.1 refund duty vs S4.3", refundDuty 7, noRefund .operating 7),
  ("6.1 delivery to receiver vs S4.4", halt 1 "R", noRelease .operating 7)]

#eval clashes.map fun (name, charter, policy) =>
  (name, established charter heldOrder, established policy heldOrder)

/-- Each clash as a docket of two stances. Without clause 11.1 the docket is a
conflict; with 11.1 the policy clause decides it. -/
def docket (charterClause policyClause : String) (charter policy : Norm) (rows : List (Entry Q Unit)) (withPolicy : Bool) :=
  resolve (records rows) view
    [⟨charterClause, .allow, .defeasible, charter.condition⟩, ⟨policyClause, .forbid, .defeasible, policy.condition⟩]
    (if withPolicy then policyOrder [policyClause] [charterClause] else [])

#guard docket "7.1" "S4.2" (printDuty 7) (noFulfillment .operating 7) heldOrder false == .conflict
#guard docket "7.1" "S4.2" (printDuty 7) (noFulfillment .operating 7) heldOrder true == .determined .forbid
#guard docket "7.1" "S4.2" (certificateDuty 7) (noFulfillment .operating 7) heldOrder true == .determined .forbid
#guard docket "7.1" "S4.3" (refundDuty 7) (noRefund .operating 7) heldOrder false == .conflict
#guard docket "7.1" "S4.3" (refundDuty 7) (noRefund .operating 7) heldOrder true == .determined .forbid
-- Clause 6.1 delivers all assets as one act, so the policy forbids the whole
-- delivery, not only the held funds. The charter needs an asset level act.
#guard docket "6.1" "S4.4" (halt 1 "R") (noRelease .operating 7) heldOrder true == .determined .forbid
-- Funds that are not held leave the charter duty in force.
#guard docket "7.1" "S4.2" (printDuty 8) (noFulfillment .operating 8)
  [observation (.sale 8 .printPaid) true "order 8", observation (.screening 8 .held) false "order 8"] true == .determined .allow

-- The two rules use different acts for the same event, so nothing in the
-- vocabulary links them; the clash is found only by naming the pair.
#guard (refundDuty 7).consequence != (noRefund .operating 7).consequence

-- Fail closed: a copy refreshed at minute 0 is usable through 72 hours.
def listRows := [observationAt 0 (.listCopy .operating .refreshedAt) 0 "list refresh",
  observationAt 0 (.screeningSystem .operating .failed) false "screening health"]
#guard established (stopSales .operating 7) listRows (viewAt timelockMinutes) == some false
#guard established (stopSales .operating 7) listRows (viewAt (timelockMinutes + 1)) == some true

-- With no Article IV record the prohibition is unresolved, not established.
-- The office must treat an unresolved prohibition as binding.
#guard established (screeningChange .operating "s1") [] == none

-- A record made at minute 0 is protected for ten years.
def recordRows := [observationAt 0 (.recordTime 3 .recordedAt) 0 "screening record 3"]
#guard established (keepRecords .operating 3) recordRows (viewAt tenYearsMinutes) == some false
#guard established (keepRecords .operating 3) recordRows (viewAt (tenYearsMinutes - 1)) == some true

end Charter.Sanctions.Checks
