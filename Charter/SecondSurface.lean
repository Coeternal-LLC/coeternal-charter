import Charter.Docket
import Law.Modules.Proviso

/-! The governance charter in Proviso. Article VIII compiles. The sentences
marked `sorry` are kept as text and are not compiled yet. -/
namespace Charter
open Legislation Legislation.Proviso

/-! Kinds of thing the text ranges over, where a bare name or number is not enough. -/
structure Manager where
  name : String
instance : Coe Manager Actor := ⟨fun m => .manager m.name⟩
instance : Coe Principal Actor := ⟨fun | .holding => .holding | .operating => .operating⟩
/-- A task, with the facts about it that clause 3.1 turns on. No evidence question supplies them yet. -/
structure AssessedTask where
  task : Task
  humanContact : Bool
  humanAccount : Bool
  independentNonhumanSigner : Bool
instance : Coe AssessedTask Task := ⟨(·.task)⟩
/-- A receiver, named by a court order. -/
structure NamedReceiver where
  order : Nat
  name : String
structure Migration where
  id : String
instance : Coe Migration Change := ⟨fun m => .provider m.id⟩
structure Measurement where
  digest : String
instance : Coe Measurement Change := ⟨fun m => .code m.digest⟩
structure Certificate where
  order : Nat
structure PrintOrder where
  order : Nat
/-- Something a customer pays for. -/
class Sold (α : Type) where
  paid : α → Cond
instance : Sold Certificate := ⟨fun c => Term.read (Q.sale c.order .certificatePaid)⟩
instance : Sold PrintOrder := ⟨fun o => Term.read (Q.sale o.order .printPaid)⟩

/-! Meanings the text uses and does not itself state. Each is a gap in the charter. -/
def reservedBusiness {c : Principal} : Business c → Bool
  | .bind | .transferInterest _ => false
  | _ => true
def launchInEffect (c : Principal) : Cond :=
  Term.both (executed (.agreement c .launch)) (Term.read (Q.handover .signedTransferDelivered))
def membersAreEntities : Cond :=
  Term.both (Term.read (Q.members .holding .entitiesOnly)) (Term.read (Q.members .operating .entitiesOnly))
def approverAuthority : Change → Cond
  | .provider migration =>
    Term.both (Term.both (launchInEffect .operating) (executed .directorCharter))
      (Term.either (Term.neg membersAreEntities) (Term.read (Q.preservation migration .articlePreserved)))
  | _ => Term.both (launchInEffect .operating) (executed .directorCharter)
def publicSince (change : Change) (minutes : Nat) : Cond :=
  Term.atLeast .clock (.plus (.read (Q.publication change .publishedAt)) (.literal minutes))

party "the office" := Actor.office, Issuer.office
party "the bank" := Issuer.bank
party "the member" := Actor.memberProcedure
party "the key holders" := Actor.keyHolders
party "the Founding Member" := Actor.founder
party "the Operating Company" := Owner.entity .operating, Principal.operating, Actor.operating, Entity.operating
party "the Holding Company" := Owner.entity .holding, Principal.holding, Actor.holding, Entity.holding
party "the Administrative Agent" := Actor.agentCompany, Entity.agentCompany
party "the trust" := Owner.trust
party "the Court of Chancery" := Actor.chancery
party "the Attorney General" := Actor.attorneyGeneral

category "company" := Principal
category "motion" of company := Motion
category "manager" := Manager
category "task" := AssessedTask
category "change" := Change
category "migration" := Migration
category "person" := String
category "trustee" := String
category "conflicted payment" := Nat
category "named receiver" := NamedReceiver
category "request" := Nat
category "private record" := String
category "certificate" := Certificate
category "print order" := PrintOrder
category "order" := Nat
category "customer" := Nat
category "deletion request" := Nat
category "entity" := Entity
category "year" := Nat
category "obligation" := Obligation
category "dissolution decree" := Nat
category "cancellation" := Nat
category "key" := String
category "measurement" := Measurement
category "clause of the compliance policy" := String
category "definition in this charter" := String
category "operator" := String
category "operator entry" := String
category "registered key" := String
act "pay" := pay
act "amend" := amend


sorry "This charter governs the Holding Company and the Operating Company."
sorry "The Administrative Agent is a separate entity."
sorry "The designation schedule identifies the three entities and the Founding Member."
sorry "Together, the two companies and the Administrative Agent are the three entities referred to in this charter."
sorry "The current edition governs until the handover described in clause 1.2."
sorry "The launch edition then takes effect."

article I "Membership"
  asset "the operating wallet" := Asset.operatingWallet
  asset "the holding wallet" := Asset.holdingWallet

  "The Operating Company owns the operating wallet."
  "The Holding Company owns the holding wallet."

  clause 1.1 "Current members"
    party "the sole member of _" := fun (c : Principal) => match c with
      | .holding => Actor.founder
      | .operating => Actor.holding
    condition "_'s current operating agreement has been executed" := fun (c : Principal) => executed (.agreement c .current)
    act "bind _" := fun (who : Actor) (c : Principal) (serial : Nat) => Effect.exercise who c ⟨serial, .bind⟩
    act "amend the operating agreement of _" := fun (who : Actor) (c : Principal) (serial : Nat) => Effect.exercise who c ⟨serial, .amendAgreement⟩
    act "dissolve _" := fun (who : Actor) (c : Principal) (serial : Nat) => Effect.exercise who c ⟨serial, .dissolve⟩
    act "transfer the interest in the Holding Company" := fun (who : Actor) (serial : Nat) => Effect.exercise who .holding ⟨serial, .transferInterest rfl⟩

    "The sole member of the Holding Company is the Founding Member."
    "The sole member of the Operating Company is the Holding Company."
    "Once a company's current operating agreement has been executed, its sole member has the following powers:"
    "1. To bind the company."
    "2. To amend the company's operating agreement."
    "3. To dissolve the company."
    "Once the Holding Company's current operating agreement has been executed, the Founding Member has the power to transfer the interest in the Holding Company."

  clause 1.2 "Handover"
    condition "_ has executed its launch agreement" := fun (c : Principal) => executed (.agreement c .launch)
    condition "the signed transfer has been delivered" := Term.read (Q.handover .signedTransferDelivered)
    act "follow this charter's procedure for _" := fun (who : Actor) (c : Principal) => Effect.useProcedure who c

    status "_'s launch agreement is in effect"

    "Once any company has executed its launch agreement and the signed transfer has been delivered, the member must follow this charter's procedure for that company."
    added "A company's launch agreement is in effect when that company has executed its launch agreement and the signed transfer has been delivered."

  clause 1.3 "Joint resolutions"
    act "record a joint resolution on behalf of _ on _" := fun (who : Actor) (c : Principal) (m : Motion c) => Effect.recordPart who c m
    condition "the resolution identifies _'s part in _" := fun (c : Principal) (m : Motion c) => Term.read (Q.decision c m .directorResolved)

    "The office may record a joint resolution on behalf of any company on any motion if the resolution identifies that company's part in that motion."

  clause 1.4 "Autonomy"
    status "_ is autonomous" := autonomous
    condition "every member of _ is an entity" := fun (c : Principal) => Term.read (Q.members c .entitiesOnly)

    "Each company is autonomous when every member of the Holding Company is an entity and every member of the Operating Company is an entity."
    "“Autonomy has been attained” means the Holding Company is autonomous and the Operating Company is autonomous."

end I

article II "Management"

  clause 2.1 "Reserved business"
    condition "_ concerns a reserved matter" := fun {c : Principal} (m : Motion c) => (Term.literal (reservedBusiness m.business) : Cond)
    act "obtain the Director's decision on _" := fun (who : Actor) {c : Principal} (m : Motion c) => Effect.obtainDecision who c m

    sorry "Reserved matters comprise retaining the manager, replacing the manager, appointing a successor, amending the operating agreement, dissolving the company and delegating a task under Article III."
    "The member must obtain the Director's decision on the motion when the launch agreement is in effect and the motion concerns a reserved matter."
      read as "When any company's launch agreement is in effect and any motion concerns a reserved matter, the member must obtain the Director's decision on that motion."

  clause 2.2 "Decisions and signatures"
    condition "_ has executed its recognition instrument" := fun (c : Principal) => executed (.recognition c)
    condition "the Director has resolved _" := fun {c : Principal} (m : Motion c) => Term.read (Q.decision c m .directorResolved)
    condition "the office has signed the record for _" := fun {c : Principal} (m : Motion c) => Term.read (Q.signature c m .officeSignedRecord)
    status "the Director's decision on _ counts as the member's written act" := fun {c : Principal} (m : Motion c) => Effect.memberWriting c m

    "Once the company has executed its recognition instrument, a Director decision on that company's motion counts as the member's written act if the office signs the decision record."
      read as "Once any company has executed its recognition instrument, the Director's decision on any motion counts as the member's written act if the Director has resolved that motion and the office has signed the record for that motion."

  clause 2.3 "Ordinary business"
    act "bind _ in the ordinary course" := fun (who : Actor) (c : Principal) (serial : Nat) => Effect.exercise who c ⟨serial, .bind⟩
    condition "the Director charter has been executed" := executed .directorCharter
    condition "the office lists _ as retained by _" := fun (m : Manager) (c : Principal) => Term.read (Q.hiredManager c m.name .retained)

    "The manager has power to bind the company in the ordinary course if the launch agreement is in effect, the Director charter has been executed, and the office lists the manager as retained."
      read as "Once the office lists a manager as retained by a company, that manager has power to bind that company in the ordinary course while that company's launch agreement is in effect and the Director charter has been executed."

  clause 2.4 "Replacement"
    condition "the office records the replacement of _ for _" := fun (m : Manager) (c : Principal) => Term.neg (Term.read (Q.hiredManager c m.name .retained))
    condition "the successor to _ has been configured for _" := fun (m : Manager) (c : Principal) => Term.read (Q.succession c m.name .successorConfigured)
    act "take on further work for _" := fun (who : Actor) (c : Principal) => Effect.undertakeTasks who c
    act "give the successor new work for _" := fun (who : Actor) (c : Principal) => Effect.assignSuccessor who c

    "Once the office records the replacement, the outgoing manager must not take on further work for the company."
      read as "Once the office records the replacement of any manager for any company, that manager must not take on further work for that company."
    "If the office records the replacement and the successor has not been configured, the office must not give the successor new work."
      read as "If the office records the replacement of any manager for any company and the successor to that manager has not been configured for that company, the office must not give the successor new work for that company."

  clause 2.5 "Limits of authority"
    act "act on _" := fun (who : Actor) {c : Principal} (m : Motion c) => Effect.exercise who c m
    act "impair the Director's authority over _" := fun (who : Actor) (c : Principal) => Effect.impairDirector who c

    "The manager must not act on a motion if it concerns a reserved matter."
      read as "If a motion concerns a reserved matter, a manager must not act on that motion."
    "The manager must not impair the Director's authority."
      read as "A manager must not impair the Director's authority over a company."

end II

article III "Administrative agency"

  clause 3.1 "Necessity"
    status "_ requires a human intermediary" := necessaryIntermediary
    condition "the vendor for _ requires a human contact" := fun (t : AssessedTask) => (Term.literal t.humanContact : Cond)
    condition "the vendor for _ requires a human account holder" := fun (t : AssessedTask) => (Term.literal t.humanAccount : Cond)
    condition "_ is code signing without an independent nonhuman signer" := fun (t : AssessedTask) => (Term.literal (t.task == .signCode && !t.independentNonhumanSigner) : Cond)
    act "delegate _ to the Administrative Agent for _" := fun (who : Actor) (t : AssessedTask) (c : Principal) (serial : Nat) => Effect.exercise who c ⟨serial, .delegate t.task⟩

    "A task requires a human intermediary if the vendor requires a human contact, the vendor requires a human account holder, or the task is code signing without an independent nonhuman signer."
      read as "A task requires a human intermediary if the vendor for that task requires a human contact, the vendor for that task requires a human account holder, or that task is code signing without an independent nonhuman signer."
    "The member must not delegate the task to the Administrative Agent unless the task requires a human intermediary."
      read as "The member must not delegate any task to the Administrative Agent for any company unless that task requires a human intermediary."

  clause 3.2 "Eligible tasks"
    sorry "Eligible assignments comprise service of process, handling notices, managing domains, managing email, managing the shared drive, managing the GitHub organization, managing model access and code signing."

  clause 3.3 "Individual delegations"
    sorry "Once the member authorizes a specific task through the Director procedure, the Administrative Agent has power to perform that task for the company."

  clause 3.4 "Agency instruments"
    status "_ is a grantor of authority to the Administrative Agent" := grantor
    condition "_'s own agency grant has been executed" := fun (c : Principal) => executed (match c with | .operating => Instrument.agency | .holding => .jointAgency .holding)

    "Each company is a grantor of authority to the Administrative Agent when its own agency grant has been executed."

end III

article IV "Approval of changes"

  clause 4.1 "Approving authority"
    act "approve _" := fun (who : Actor) (change : Change) => Effect.approve who change
    condition "the verifier has attested that the successor in _ preserves Article X" := fun (m : Migration) => Term.read (Q.preservation m.id .articlePreserved)

    "If the Operating Company's launch agreement is in effect and the Director charter has been executed, the Administrative Agent has power to approve the proposed change."
      read as "If the Operating Company's launch agreement is in effect and the Director charter has been executed, the Administrative Agent has power to approve any change."
    sorry "The Administrative Agent is the designated approver for office code changes, migrations to a successor provider and changes to its own role."
    "The Administrative Agent has power to approve a migration only when autonomy has not been attained or the verifier has attested that the successor preserves Article X."
      read as "The Administrative Agent has power to approve a migration only when autonomy has not been attained or the verifier has attested that the successor in that migration preserves Article X."

  clause 4.2 "Publication period"
    status "the publication period for _ is complete" := publicationComplete
    condition "_ has been public for seventy-two hours" := fun (change : Change) => publicSince change (72 * 60)
    condition "_ has been public" := fun (change : Change) => publicSince change 0

    "The publication period for a change is complete if the same change has been public for seventy-two hours."
    "The publication period for a change is complete if autonomy has not been attained and the same change has been public."

  clause 4.3 "Effect of a change"
    status "_ takes effect" := effective
    condition "the Administrative Agent has authority to approve _" := approverAuthority
    condition "the Administrative Agent has signed _" := fun (change : Change) => Term.read (Q.approval change .signedApproval)

    "A change takes effect when the Administrative Agent has authority to approve it, the Administrative Agent has signed it, and the publication period for the same change is complete."

end IV

article V "Trust administration"

  clause 5.1 "Settlor powers"
    condition "the trust instrument has been executed" := executed .trust
    act "amend the trust" := amendTrust
    act "revoke it" := revokeTrust

    "Once the trust instrument has been executed, the Operating Company has power to amend the trust and to revoke it."

  clause 5.2 "Trustee succession"
    act "administer the trust" := fun (person : String) => Effect.trustAdministration person
    condition "_ serves as manager of the Administrative Agent" := fun (person : String) => Term.read (Q.incumbency person .agentCompanyManager)

    status "_ holds the office of trustee"

    "A person has power to administer the trust if the trust instrument has been executed and that person serves as manager of the Administrative Agent."
    added "A person holds the office of trustee when the trust instrument has been executed and that person serves as manager of the Administrative Agent."

  clause 5.3 "Conflicted payments"
    act "pay the Administrative Agent _" := fun (trustee : String) (payment : Nat) => Effect.trustPayment trustee Entity.agentCompany payment
    condition "the trust instrument authorizes _" := fun (_payment : Nat) => Issue.payAgent.unresolved

    "The trustee may pay the Administrative Agent when the trust instrument authorizes the conflicted payment."
      read as "When the trust instrument authorizes a conflicted payment, a trustee may pay the Administrative Agent that conflicted payment."
    "The trustee may pay the Administrative Agent only while the trustee holds office."
      read as "A trustee may pay the Administrative Agent a conflicted payment only while that trustee holds the office of trustee."

  clause 5.4 "Trust cash"
    asset "the trust account" := Asset.trustUSD

    added "The trust owns the trust account."
    sorry "Trust cash is included in the combined cash valuation."

end V

article VI "Receivership"

  clause 6.1 "Halt and delivery"
    status "the halt order applies to _"
    condition "the halt protocol has been executed" := executed .haltProtocol
    condition "the court orders delivery to _" := fun (r : NamedReceiver) => Term.read (Q.order r.order r.name .haltAndDeliver)
    act "halt operations for _" := fun (who : Actor) (r : NamedReceiver) => Effect.stop who r.order r.name
    act "deliver the assets to _" := fun (who : Actor) (r : NamedReceiver) => Effect.deliver who r.order r.name

    "If the halt protocol has been executed and the court orders delivery to a named receiver, the key holders must halt operations and deliver the assets to that receiver."
      read as "If the halt protocol has been executed and the court orders delivery to a named receiver, the key holders must halt operations for that receiver and deliver the assets to that receiver."
    added "The halt order applies to a named receiver when the halt protocol has been executed and the court orders delivery to that receiver."

  clause 6.2 "Release of assets"
    condition "the court directs release to _" := fun (r : NamedReceiver) => Term.read (Q.order r.order r.name .release)
    act "release the assets to _" := fun (who : Actor) (r : NamedReceiver) => Effect.release who r.order r.name

    "The key holders may release the assets to the named receiver if the halt order applies and the court directs release to that receiver."
      read as "If the halt order applies to a named receiver and the court directs release to that receiver, the key holders may release the assets to that receiver."

  clause 6.3 "Private records"
    act "give _ _ under _" := fun (who : Actor) (r : NamedReceiver) (record : String) (request : Nat) => Effect.disclose who r.order request r.name record
    condition "_ identifies _ as sought by _" := fun (request : Nat) (record : String) (r : NamedReceiver) => Term.read (Q.access r.order request r.name record .recordRequested)

    act "preserve the keys to private records" := preserveKeys

    "The key holders must preserve the keys to private records."
    "The key holders may give the named receiver a private record if the halt order applies and the request under that order identifies the record sought by that receiver."
      read as "If the halt order applies to a named receiver and a request identifies a private record as sought by that receiver, the key holders may give that receiver that private record under that request."

end VI

article VII "Continuing duties"
  inductive SaleProceeds | all deriving Repr, DecidableEq
  asset "the proceeds of its sales" := SaleProceeds.all

  "The Operating Company owns the proceeds of its sales."

  clause 7.1 "Customer obligations"
    condition "a customer pays for _" := fun {α : Type} [Sold α] (x : α) => Sold.paid x
    act "issue _ as a signed entry in the company log" := fun (who : Entity) (c : Certificate) => Effect.perform who (.certificate c.order)
    act "fulfill _ through its print provider" := fun (who : Entity) (o : PrintOrder) => Effect.perform who (.print o.order)
    condition "_ fails" := fun (order : Nat) => Term.read (Q.sale order .orderFailed)
    act "refund _" := fun (who : Entity) (order : Nat) => Effect.perform who (.refund order)
    condition "the Operating Company holds _'s data" := fun (customer : Nat) => Term.read (Q.customerData customer .held)
    act "keep _'s data confidential" := fun (who : Entity) (customer : Nat) => Effect.perform who (.privacy customer)
    condition "the Operating Company receives _" := fun (request : Nat) => Term.read (Q.deletionRequest request .received)
    condition "the deletion terms have been settled" := Issue.deletion.unresolved
    act "delete the customer data covered by _" := fun (who : Entity) (request : Nat) => Effect.perform who (.deletion request)

    "Once a customer pays for a certificate, the Operating Company must issue it as a signed entry in the company log."
    "Once a customer pays for a print order, the Operating Company must fulfill it through its print provider."
    "If an order fails, the Operating Company must refund it."
    "The company must keep customer data confidential while it holds that data."
      read as "The Operating Company must keep any customer's data confidential while the Operating Company holds that customer's data."
    "If the Operating Company receives a deletion request and the deletion terms have been settled, the Operating Company must delete the customer data covered by that request."

  clause 7.2 "Annual obligations"
    act "pay _'s annual Delaware tax for _" := fun (who : Entity) (e : Entity) (year : Nat) => Effect.perform who (.annualTax e year)
    condition "_'s annual Delaware tax for _ falls due" := fun (e : Entity) (year : Nat) => Term.read (Q.calendar e year .annualTaxDue)
    act "renew _'s registered agent for _" := fun (who : Entity) (e : Entity) (year : Nat) => Effect.perform who (.renewal e year)
    condition "renewal of _'s registered agent for _ falls due" := fun (e : Entity) (year : Nat) => Term.read (Q.calendar e year .agentRenewalDue)

    "The Holding Company must pay each entity's annual Delaware tax when it falls due."
      read as "The Holding Company must pay each entity's annual Delaware tax for any year when that entity's annual Delaware tax for that year falls due."
    "The Administrative Agent must renew each entity's registered agent when renewal falls due."
      read as "The Administrative Agent must renew each entity's registered agent for any year when renewal of that entity's registered agent for that year falls due."

  clause 7.3 "Discharge"
    status "_ is discharged by performance" := discharged
    condition "the record shows that _ has been performed" := fun (d : Obligation) => Term.read (Q.performance d .performed)

    "An obligation is discharged by performance when the record shows that it has been performed."
    sorry "The duties outstanding after a halt are the duties outstanding before it."

end VII

article VIII "Property and distributions" mode strict

  clause 8.1 "Valuation"
    statement "valuation" := valuation
    quantity "the value of the crypto in" per valuation := cryptoIn
    quantity "the cash in" per valuation := cashIn

    "“The value of crypto” means the value of the crypto in the operating wallet and the holding wallet."
    "“The cash balance” means the cash in the trust account."
    "“Valuation” means a statement by the office, as of one time and in US dollars, of the value of crypto, the cash balance reported by the bank, and held funds (defined in Article XI)."
    "“Combined holdings” means, at the most recent valuation, the value of crypto plus the cash balance, less held funds."

  clause 8.2 "Charitable overflow"
    condition "the excess has been paid" per valuation := overflowPaid

    "“The distribution threshold” means $250,000."
    "“The excess” means combined holdings minus the distribution threshold."
    "If combined holdings exceed the distribution threshold, the office must pay the excess to GiveDirectly (EIN 27-1661997) unless, at the most recent valuation, the excess has been paid."
    "The member must not amend this clause."

end VIII

article IX "Representation and public acts"

  clause 9.1 "Representation of the Administrative Agent"
    condition "the Administrative Agent has executed its operating agreement" := executed .agentCompanyAgreement
    act "bind it" := bindAgent

    "Once the Administrative Agent has executed its operating agreement, the Founding Member has power to bind it."

  clause 9.2 "Federal designations"
    condition "_ has executed its federal designation" := fun (e : Entity) => executed (.federalDesignation e)
    status "_ is _'s responsible party for federal tax identification" := fun (who : Actor) (e : Entity) => Effect.einParty who e

    "Once an entity has executed its federal designation, the Founding Member is its responsible party for federal tax identification."

  clause 9.3 "Public acts"
    condition "_ has been entered for _" := fun (decree : Nat) (e : Entity) => Term.read (Q.publicAct decree e .decreeEntered)
    status "_ is the source of _ for _" := fun (who : Actor) (decree : Nat) (e : Entity) => Effect.judicialDecree who decree e
    condition "_ of _'s certificate has been entered" := fun (cancellation : Nat) (e : Entity) => Term.read (Q.publicAct cancellation e .cancellationEntered)
    status "_ is the source of _ of _'s certificate" := fun (who : Actor) (cancellation : Nat) (e : Entity) => Effect.cancelCertificate who cancellation e

    "Once a dissolution decree has been entered for an entity, the Court of Chancery is the source of that decree."
      read as "Once a dissolution decree has been entered for an entity, the Court of Chancery is the source of that decree for that entity."
    "Once cancellation of an entity's certificate has been entered, the Attorney General is the source of that cancellation."
      read as "Once a cancellation of an entity's certificate has been entered, the Attorney General is the source of that cancellation of that entity's certificate."

end IX

article X "The office"

  clause 10.1 "Office keys"
    status "_ counts as an office key under _" := fun (key : String) (m : Measurement) => Effect.officeKey key m.digest
    condition "the verifier has attested that _ belongs to an instance of _" := fun (key : String) (m : Measurement) => Term.read (Q.attestation key m.digest .boundToInstance)

    "A key counts as an office key if the verifier has attested that the key belongs to an instance of the measurement and the measurement has taken effect."
      read as "A key counts as an office key under any measurement if the verifier has attested that that key belongs to an instance of that measurement and that measurement takes effect."

  clause 10.2 "Isolation"
    act "keep its keys beyond the reach of every individual" := fun (who : Actor) => Effect.officeDuty who .guardKeys
    act "keep its code beyond the reach of every individual except through Article IV" := fun (who : Actor) => Effect.officeDuty who .guardCode

    "Once autonomy has been attained, the office must keep its keys beyond the reach of every individual."
    "Once autonomy has been attained, the office must keep its code beyond the reach of every individual except through Article IV."

  clause 10.3 "Records"
    act "sign every action into the company log" := fun (who : Actor) => Effect.officeDuty who .recordActions
    act "encrypt each private record to the key holders" := fun (who : Actor) => Effect.officeDuty who .encryptPrivate

    "Once autonomy has been attained, the office must sign every action into the company log."
    "Once autonomy has been attained, the office must encrypt each private record to the key holders."

  clause 10.4 "Certification"
    act "make each vendor call through an adapter that checks the call's certificate against this charter" := fun (who : Actor) => Effect.officeDuty who .certifyCalls

    "Once autonomy has been attained, the office must make each vendor call through an adapter that checks the call's certificate against this charter."

end X

article XI "Compliance"
  quantity "the total of funds for held orders" per valuation := heldFunds

  "“Held funds” means the total of funds for held orders reported by the office."

  clause 11.1 "Compliance policy"
    act "follow the compliance policy" := followPolicy
    status "_ is superior to each clause of this charter" := superior
    status "_ is superior to each definition in the compliance policy" := superiorDefinition

    "Each company must follow the compliance policy."
    "A clause of the compliance policy is superior to each clause of this charter."
    "A definition in this charter is superior to each definition in the compliance policy."

  clause 11.2 "Governing text"
    status "the English text of this charter is superior to its Proviso reading" := Effect.superiorText "charter"

    sorry "“Proviso reading” means the readings that the pinned version of Proviso gives a sentence."
    "The English text of this charter is superior to its Proviso reading."

  clause 11.3 "Signed entries"
    condition "the designation schedule names _ as the Founding Member" := fun (operator : String) => Term.read (Q.designation operator .foundingMember)
    condition "_ of _ signed _" := fun (key operator entry : String) => Term.both (Term.read (Q.operatorKey operator key .registered)) (Term.read (Q.signedEntry entry key .verified))
    status "_ counts as the Founding Member's written act" := founderWriting

    "Once the designation schedule names the operator as the Founding Member, an operator entry counts as the Founding Member's written act if the operator's registered key signed it."
      read as "Once the designation schedule names any operator as the Founding Member, any operator entry counts as the Founding Member's written act if any registered key of that operator signed that entry."

end XI
end Charter
