import Charter

namespace Charter.Sanctions
open Legislation Charter

/-!
# AML and sanctions compliance policy
Draft · 10 December 2026 · not adopted

This policy binds the Holding Company, the Operating Company and the
Administrative Agent. Each adopts it separately. Clause numbers carry an S so
they never collide with charter clauses.
-/

/-!
## S1 Definitions

“OFAC” means the Office of Foreign Assets Control of the United States
Department of the Treasury. “Listed person” means a person or digital currency
address on the SDN List or the Consolidated Sanctions List that OFAC publishes.
The grammar has no “means” form yet, so each definition below is a phrasebook
reading and not a checked sentence.
-/

inductive Place | cuba | iran | northKorea | crimea | donetsk | luhansk | elsewhere
  deriving Repr, DecidableEq

def blocked : Place → Bool
  | .elsewhere => false
  | _ => true

phrasebook BlockedPlacesTerms where
  | "Blocked places" => fun p => blocked p = true
  | "Cuba" => Place.cuba
  | "Iran" => Place.iran
  | "North Korea" => Place.northKorea
  | "the Crimea region of Ukraine" => Place.crimea
  | "the so-called Donetsk People's Republic region of Ukraine" => Place.donetsk
  | "the so-called Luhansk People's Republic region of Ukraine" => Place.luhansk

theorem blockedPlaces :
  legal_fact "Blocked places comprise Cuba, Iran, North Korea, the Crimea region of Ukraine, the so-called Donetsk People's Republic region of Ukraine and the so-called Luhansk People's Republic region of Ukraine." using BlockedPlacesTerms() := by
    intro p
    cases p <;> unfold BlockedPlacesTerms.«Blocked places» <;> decide

/-- A list copy is stale after seventy-two hours, the same window as the
publication period for office code under charter clause 4.2. OFAC sets no
number. -/
def staleAfterMinutes : Nat := timelockMinutes

def screeningUnavailable (e : Entity) : Cond :=
  .either (.read (Q.screeningSystem e .failed))
    (Term.atLeast .clock (.plus (.read (Q.listCopy e .refreshedAt)) (.literal (staleAfterMinutes + 1))))

/-!
## S2 Screening

A company must not complete a sale when it has not screened the customer. A
company must not make a payment when it has not screened the payee. A company
must not complete a sale when screening is unavailable. A company must not make
a payment when screening is unavailable. Each company must update its copy of
OFAC's lists every day.
-/

phrasebook ScreeningTerms (e : Entity) (txn : Nat) where
  | "A company" => e.asActor
  | "Each company" => e.asActor
  | "complete a sale" => fun (who : Actor) => Effect.sanctions who (.completeSale txn)
  | "make a payment" => fun (who : Actor) => Effect.sanctions who (.makePayment txn)
  | "update its copy of OFAC's lists every day" => fun (who : Actor) => Effect.sanctions who .updateLists
  | "it has screened the customer" => (Term.read (Q.screening txn .customerScreened) : Cond)
  | "it has screened the payee" => (Term.read (Q.screening txn .payeeScreened) : Cond)
  | "screening is unavailable" => screeningUnavailable e

def screenCustomer (e : Entity) (txn : Nat) : Norm :=
  legal_rule "S2.1" "A company must not complete a sale when it has not screened the customer." using ScreeningTerms(e, txn)
def screenPayee (e : Entity) (txn : Nat) : Norm :=
  legal_rule "S2.2" "A company must not make a payment when it has not screened the payee." using ScreeningTerms(e, txn)
def stopSales (e : Entity) (txn : Nat) : Norm :=
  legal_rule "S2.3" "A company must not complete a sale when screening is unavailable." using ScreeningTerms(e, txn)
def stopPayments (e : Entity) (txn : Nat) : Norm :=
  legal_rule "S2.4" "A company must not make a payment when screening is unavailable." using ScreeningTerms(e, txn)
def updateLists (e : Entity) : Norm :=
  legal_rule "S2.5" "Each company must update its copy of OFAC's lists every day." using ScreeningTerms(e, 0)

/-!
## S3 Prohibited dealings

A company must not complete a sale when the customer is a listed person. A
company must not make a payment when the payee is a listed person. A company
must not complete a sale when the customer is in a blocked place. A company must
not complete a sale when it has not located the customer.
-/

phrasebook DealingTerms (e : Entity) (txn : Nat) where
  | "A company" => e.asActor
  | "complete a sale" => fun (who : Actor) => Effect.sanctions who (.completeSale txn)
  | "make a payment" => fun (who : Actor) => Effect.sanctions who (.makePayment txn)
  | "the customer is a listed person" => (Term.read (Q.screening txn .customerListed) : Cond)
  | "the payee is a listed person" => (Term.read (Q.screening txn .payeeListed) : Cond)
  | "the customer is in a blocked place" => (Term.read (Q.screening txn .customerInBlockedPlace) : Cond)
  | "it has located the customer" => (Term.read (Q.screening txn .customerLocated) : Cond)

def listedCustomer (e : Entity) (txn : Nat) : Norm :=
  legal_rule "S3.1" "A company must not complete a sale when the customer is a listed person." using DealingTerms(e, txn)
def listedPayee (e : Entity) (txn : Nat) : Norm :=
  legal_rule "S3.2" "A company must not make a payment when the payee is a listed person." using DealingTerms(e, txn)
def blockedCustomer (e : Entity) (txn : Nat) : Norm :=
  legal_rule "S3.3" "A company must not complete a sale when the customer is in a blocked place." using DealingTerms(e, txn)
def unlocatedCustomer (e : Entity) (txn : Nat) : Norm :=
  legal_rule "S3.4" "A company must not complete a sale when it has not located the customer." using DealingTerms(e, txn)

/-!
## S4 Held funds

If a company receives funds from a listed person, the company must hold those
funds. A company must not fulfill the order when the company holds the funds for
the order. A company must not refund the order when the company holds the funds
for the order. A company must not release the funds unless OFAC has authorized
the release. If the company holds the funds for the order, the Administrative
Agent must report the funds to OFAC within ten business days. If a company held
funds at midyear, the Administrative Agent must file the annual report of held
funds by 30 September.
-/

phrasebook HeldTerms (e : Entity) (txn : Nat) where
  | "A company" => e.asActor
  | "the company" => e.asActor
  | "the Administrative Agent" => administrativeAgent.asActor
  | "hold those funds" => fun (who : Actor) => Effect.sanctions who (.holdFunds txn)
  | "fulfill the order" => fun (who : Actor) => Effect.sanctions who (.fulfill txn)
  | "refund the order" => fun (who : Actor) => Effect.sanctions who (.refund txn)
  | "release the funds" => fun (who : Actor) => Effect.sanctions who (.release txn)
  | "report the funds to OFAC within ten business days" => fun (who : Actor) => Effect.sanctions who (.reportHeld txn)
  | "a company receives funds from a listed person" => (Term.read (Q.screening txn .fromListedPerson) : Cond)
  | "the company holds the funds for the order" => (Term.read (Q.screening txn .held) : Cond)
  | "OFAC has authorized the release" => (Term.read (Q.license txn .authorizesRelease) : Cond)

def holdFunds (e : Entity) (txn : Nat) : Norm :=
  legal_rule "S4.1" "If a company receives funds from a listed person, the company must hold those funds." using HeldTerms(e, txn)
def noFulfillment (e : Entity) (txn : Nat) : Norm :=
  legal_rule "S4.2" "A company must not fulfill the order when the company holds the funds for the order." using HeldTerms(e, txn)
def noRefund (e : Entity) (txn : Nat) : Norm :=
  legal_rule "S4.3" "A company must not refund the order when the company holds the funds for the order." using HeldTerms(e, txn)
def noRelease (e : Entity) (txn : Nat) : Norm :=
  legal_rule "S4.4" "A company must not release the funds unless OFAC has authorized the release." using HeldTerms(e, txn)
def reportHeld (e : Entity) (txn : Nat) : Norm :=
  legal_rule "S4.5" "If the company holds the funds for the order, the Administrative Agent must report the funds to OFAC within ten business days." using HeldTerms(e, txn)

phrasebook AnnualReportTerms (year : Nat) where
  | "the Administrative Agent" => administrativeAgent.asActor
  | "file the annual report of held funds by 30 September" => fun (who : Actor) => Effect.sanctions who (.annualReport year)
  | "a company held funds at midyear" => (Term.read (Q.sanctionsCalendar year .heldAtMidyear) : Cond)

def annualReport (year : Nat) : Norm :=
  legal_rule "S4.6" "If a company held funds at midyear, the Administrative Agent must file the annual report of held funds by 30 September." using AnnualReportTerms(year)

/-!
## S5 Changes to screening

A company must not change its screening rules unless the change has taken
effect. A change takes effect only under charter Article IV, so the lists, the
blocked places and the staleness limit change on the same public, timelocked
path as any office code.
-/

phrasebook ScreeningChangeTerms (e : Entity) (digest : String) where
  | "A company" => e.asActor
  | "change its screening rules" => fun (who : Actor) => Effect.sanctions who (.changeScreening (.code digest))
  | "the change has taken effect" => clearedChange (.code digest)

def screeningChange (e : Entity) (digest : String) : Norm :=
  legal_rule "S5.1" "A company must not change its screening rules unless the change has taken effect." using ScreeningChangeTerms(e, digest)

/-!
## S6 Refunds

A company must not refund the order when it has not routed the refund to the
payer.
-/

phrasebook RefundTerms (e : Entity) (txn : Nat) where
  | "A company" => e.asActor
  | "refund the order" => fun (who : Actor) => Effect.sanctions who (.refund txn)
  | "it has routed the refund to the payer" => (Term.read (Q.screening txn .refundToPayer) : Cond)

def refundToPayer (e : Entity) (txn : Nat) : Norm :=
  legal_rule "S6.1" "A company must not refund the order when it has not routed the refund to the payer." using RefundTerms(e, txn)

/-!
## S7 Records and review

A company must not delete a sanctions record unless the retention period has
ended. The retention period is ten years from the record; for held funds the
record that starts it is the release. The Administrative Agent must review this
policy when the review falls due.
-/

/-- Ten years in minutes, counting 3,653 days so that leap days never shorten it. -/
def tenYearsMinutes : Nat := 3653 * 24 * 60

def retentionEnded (record : Nat) : Cond :=
  Term.atLeast .clock (.plus (.read (Q.recordTime record .recordedAt)) (.literal tenYearsMinutes))

phrasebook RecordTerms (e : Entity) (record year : Nat) where
  | "A company" => e.asActor
  | "The Administrative Agent" => administrativeAgent.asActor
  | "delete a sanctions record" => fun (who : Actor) => Effect.sanctions who (.deleteRecord record)
  | "review this policy" => fun (who : Actor) => Effect.sanctions who (.review year)
  | "the retention period has ended" => retentionEnded record
  | "the review falls due" => (Term.read (Q.sanctionsCalendar year .reviewDue) : Cond)

def keepRecords (e : Entity) (record : Nat) : Norm :=
  legal_rule "S7.1" "A company must not delete a sanctions record unless the retention period has ended." using RecordTerms(e, record, 0)
def review (year : Nat) : Norm :=
  legal_rule "S7.3" "The Administrative Agent must review this policy when the review falls due." using RecordTerms(.agentCompany, 0, year)

end Charter.Sanctions
