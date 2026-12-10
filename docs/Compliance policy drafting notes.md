# Compliance policy drafting notes

These notes accompany the draft AML and sanctions compliance policy in `Charter/Sanctions.lean` and charter clause 11.1. Each item is open unless marked otherwise.

## Settled in this draft

* Rules and definitions rank in opposite directions
  * Policy rules prevail over charter rules (11.1, priority order `policyOrder`)
  * Charter definitions prevail over policy definitions (11.1); the build fails if the policy defines a charter term
  * The policy therefore says "entity" for its three parties; the charter's "company" means only the Holding and Operating Companies
* Policy fulfilment and refund rules use the charter's own acts (`Effect.perform`), so clashes with 7.1 are found from the acts alone
* `legal_definition` added to the grammar (law-dsl); policy definitions are checked sentences
* Stale list limit tied to the charter's 72 hour publication period
* Ten year retention for every sanctions record, from the release for held funds
* Russia and Belarus blocked although not under a full OFAC embargo
  * Commerce Department export controls can require a license to ship goods there; whether printed shirts fall under the 2024 tariff chapters was not confirmed
  * U.S. bans on certain IT and cloud services to Russia would reach the evals service
* English governs over the Proviso reading, in the charter (11.2) and in the policy (1.2)
  * Chosen because the English carries obligations the reading does not yet capture
  * "Proviso reading" is a charter term; the policy uses it without defining it

## Governing text

* A known difference between the English and the Proviso reading is a defect in the reading
  * Who may declare a difference, and on what evidence: open
  * Whether the office pauses the affected act meanwhile: open; pausing suits prohibitions but would breach duties such as refunds
  * The fix goes through Article IV like any office code
* "The pinned version of Proviso" points at the package manifest; the language still lives in the repository named law-dsl, package Legislation

## Signing

* The policy is adopted by signed entries in the company record, not on paper; rendered copies bind no one
* 11.3 recognizes an operator entry signed with the operator's registered key as the Founding Member's written act, once the designation schedule names that operator
* `signingAuthority` (code under 11.3) states what a signer must have: designation, a registered key, and the power to bind the entity under 1.1 or 9.1
  * Current edition only; after the handover the Founding Member has no such power and the launch edition's procedure applies
* `record-op sign-source` refuses to write an adoption entry unless the Lean kernel accepts a certificate for that signer, entity and moment, built from the company record and the designation schedule at the committed source
  * The certificate's Lean text and hash go in the entry; `verify -certificates CHARTER` rechecks it in a checkout at the same commit
* Receipts that the operating agreements were executed are operator attestations (`record-op attest-instrument`) pointing at the 4 December entries 102 (Word), 104 (Creator) and 192 (Spirit)
  * Those entries were imported from the Sheet and are covered by the 6 December cover attestation, not signed one by one, and carry no hash of the agreement itself
  * Open: hash each executed agreement file into its attestation
* The record verifier, not Proviso, joins a signature to its key (design decisions 13b)
* The operator key is published at rachelshu.com/keys, outside the record, so the registry's self-signed first entry is no longer the only claim

## Before signing

* Push law-dsl branch `legal-definition` and merge; this branch pins the charter to that commit
* Decide whether the Administrative Agent signs the same text or a short adoption instrument naming it
* Confirm the signatory blocks against the operating agreements

## Charter changes the policy needs

* 6.1 Halt and delivery: "the assets" is one act, so the policy's release of one order's held funds never meets it
  * Make delivery an act on each asset, so held funds can be carved out by 4.2 under 11.1
  * Delivery of held funds to a receiver needs an OFAC license; the receiver takes them still held
* 8.2 Charitable overflow and 8.3 Distribution: the crypto valuation counts held funds
  * Exclude held funds from combined holdings, or value them at zero
  * The distribution act needs the same asset level form as 6.1
* 7.1 Deletion duty: meets 7.1 Retention of the policy once the deletion terms are settled; under 11.1 retention wins, so the deletion terms should say so
* Article III: 4.3 Reports gives the Administrative Agent the OFAC filings; 3.2 Eligible tasks does not list them
  * Under 11.1 the policy prevails, but add "sanctions reporting" to 3.2 so the delegation path is explicit
* 10.4 Certification: the adapter checks calls against "this charter"; 11.1 now brings the policy in, so the adapter must load the policy rules too
* The charter does not govern the Administrative Agent; 11.1 binds only the two companies, and the Administrative Agent adopts the policy by signing it
* The charter predates the decision of 10 December 2026 that the Administrative Agent is seller of record for card sales; 7.1 still names only the Operating Company

## Grammar and vocabulary

* Priority words ("notwithstanding", "subject to", "except as provided in") still fail preflight; 11.1 states rank as a status sentence and the code supplies the order
* "and" cannot appear inside a phrase, so the charter calls the document "the compliance policy"
* A definition whose meaning is a noun phrase with "or" or "and" cannot be written; 1.1 splits the lists into a separate `comprise` sentence
* No business day or date tokens
  * "within ten business days" (4.3) and "by 30 September" (4.3) sit in the wording of the duty and are not computed
  * "every day" (2.3) is a recurring duty; only the 72 hour stop (2.2) is computed
* Ten years is counted as 3,653 days
* Unresolved conditions: a prohibition with "unless" and no evidence either way (4.2, 5.1) evaluates as unresolved, not prohibited
  * The office must treat unresolved prohibitions as binding; write that into Article X or the office spec
* Act matching is done for fulfilment and refund only; sale, payment, release and deletion acts still differ between the documents

## Precision limits

* Listed person: name matching is fuzzy; the rules trust the office's yes or no
* Location: IP geolocation is a guess, a VPN defeats it, and the edges of the Donetsk and Luhansk regions are not clear at address level
* Funds from a listed person: only the sending address is checked
  * OFAC also reaches property in which a listed person has an interest, including entities 50 percent or more owned by listed persons
* Release authorization: the scope of an OFAC license is read by a person, not the office

## Operations

* Daily download job from OFAC's Sanctions List Service on the outside scheduler; log the file hash in the company log
* Health check alert when the list copy is more than 24 hours old, well before the 72 hour stop
* OFAC Reporting System account for the Administrative Agent's filings
