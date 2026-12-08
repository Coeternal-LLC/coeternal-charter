# Coeternal charter in Lean 4

Read [the charter clause by clause](CHARTER.md). Each provision appears beside the Lean definitions that implement it. The source for both the GitHub view and the Verso reader is [Charter.lean](Charter.lean). All example records are fictional. The agreed scope is the local governance diagnostic. The original agreements and the Framework were not independently reconciled.

From this directory, use Lean 4.36.0 and Git credentials with read access to both private repositories.

```sh
lake build
lake exe charter
lake exe charter gaps
```

To render the full charter with Verso, run `lake build :literateHtml` and open `.lake/build/literate-html/index.html`. After editing the literate source, run `python3 scripts/charter_markdown.py` to refresh the GitHub view.

The default build checks the examples. The first reader command explains six cases, including a single resolution used by both companies and a manager binding Spirit in the ordinary course. The second prints the open drafting docket. Lake fetches the legislative DSL at the commit pinned in the package manifest.

| File | Contents |
|---|---|
| [Charter/Terms.lean](Charter/Terms.lean) | Identified parties, companies, motions, instruments, changes, assets, obligations and admissible evidence |
| [Charter.lean](Charter.lean) | Governance provisions, trust and payment decisions, duties and asset schedule |
| [Charter/Docket.lean](Charter/Docket.lean) | Drafting questions and assumptions |
| [Checks.lean](Charter/Checks.lean) | Working examples and assertions, including cross-company evidence and outstanding duties |

## Where Go fits

The GitHub review on December 8 covered the four repositories visible in Coeternal-LLC, the director-office branch and PR inventory, and relevant source files. The office on main is Go. Its charter file describes itself as a dry-run placeholder. [Go port](https://github.com/Coeternal-LLC/director-office/pull/1) · [Office charter at the reviewed main commit](https://github.com/Coeternal-LLC/director-office/blob/0a0196f5d4ef7870655485152d3e9bbff108b12d/charter/CHARTER.md)

| Existing work | Relationship to the charter |
|---|---|
| Merged record format, registry and signature/chain verifier | A verified entry can provide a document reference. Its writer, record type and named subject still have to match the charter question. [PR 7](https://github.com/Coeternal-LLC/director-office/pull/7) |
| Merged vendor evidence collection | Source, time, cursor and recorded gaps belong to the evidence collector. A missing vendor observation remains unknown. [PR 10](https://github.com/Coeternal-LLC/director-office/pull/10) |
| Decision-form branch | The Go form records the act, arguments, validity and problems. A future importer could use a verified, valid decision if its principal and action are identifiable. This branch had diverged from main at review. [Go decision forms](https://github.com/Coeternal-LLC/director-office/blob/feature/decision-forms/internal/office/decision.go) |
| Open auditor PR | Reconciliation covers missing results, tool failures, workspace continuity, collection failures, OpenRouter usage and Cloudflare token activity. The auditor's findings feed board review. Choosing the auditor's authority and access is still a charter decision. [PR 22](https://github.com/Coeternal-LLC/director-office/pull/22) |
| Local TypeScript diagnostic | Continues to trace capability holders, control concentration, private access and availability across both horizons. Its role differs from interpreting a scoped legal designation. |

This package adds no collector, operational diagnostic or Go adapter. An importer would need an explicit mapping from an authenticated record to the named company, motion, instrument and issuer. The examples can cite one document twice when it covers both principals. Receipt references alone do not authenticate the document.

## Interpretation boundaries

The common vocabulary is narrow. A motion identifier represents the underlying instrument or transaction, and its payload distinguishes the manager, action or delegated task. External intake must bind those identifiers correctly. An executed instrument receipt attests to execution of the **specific modeled text**. A receipt for any agreement bearing a similar title is insufficient. No real receipts ship in this package.

The edition is chosen explicitly. Launch conditions include the documentary handover and the relevant executed agreement. Full title history, competing editions, every condition of an actual transfer, and authentication of office signatures remain outside the model. The generic signing-recognition and Creator agency instruments are places for an actual documentary basis. No such texts were located in the diagnostic.

The duty workflow demonstrates identified discharge. Waiver, release and reparation require future substantive provisions. The asset schedule transcribes the diagnostic's ownership allocations and leaves unknown title open. The model checks the overflow threshold against combined cash and crypto valuations and holds distribution until title is settled; it does not operate the sweep. The court and EIN entries report the local model's attribution. They are not independent conclusions about external law.

## Attribution and reliance

Run `lake exe charter renewal` for the revoked domain-renewal example. [The general law library](https://github.com/Coeternal-LLC/law-dsl/blob/b3abaee45d76f5871b66061d8d35b9aea2df00aa/Law/Library/Attribution.lean) holds identified assertions and the common reliance rule. [The AAF module](https://github.com/Coeternal-LLC/law-dsl/blob/b3abaee45d76f5871b66061d8d35b9aea2df00aa/Law/Modules/AAF.lean) supplies registration, verification and escrow conditions. [The proposed Coeternal rules](Charter/Renewal.lean) supply the parties, evidence questions and governing terms. [The two dossiers and checks](Charter/RenewalChecks.lean) use fictional documents.

The shared library exposes `says` as a typed drafting expression. An assertion carries a speaker, capacity, occasion and proposition. Wiring it to an evidence vocabulary requires a proof that the receipt issuer matches the speaker's issuing identity. An attestation that Word says it may renew can coexist with a contrary statement from Spirit. Only an applicable rule can attach an effect to either.

The **illustrative reliance clause** binds Spirit to a particular renewal if the registrar completed it in reliance on Spirit's authenticated representation of authority for that renewal. A credential must also pass the holder, expiry and published-status checks. A letter must pass its signature check. The example registration clause empowers the member to register the office. These provisions are hypothetical and require their own drafting decision before adoption.

| Minute | Dossier |
|---|---|
| 1 | Spirit designates Word. The mandate originally expires at minute 30. |
| 8 | Spirit issues a representation of authority. The directory publishes an active registration and claim. Its six-minute maximum status age makes this bulletin usable before minute 14. |
| 10 | Spirit withdraws the mandate with immediate effect. |
| 12 | The registrar verifies the presentation or letter and completes renewal 17 in reliance. Each medium is a separate case. |
| 14 | A new bulletin reports the individual claim revoked and the registration still active. The prior bulletin has reached its maximum age. |
| 17–20 | A court order supplies the modeled basis for directory disclosure. A reviewer assesses the earlier transaction using the vendor's minute-12 evidence cutoff. |

The reader assumes a model with access to the relevant records and evaluates the designated historical view. Its observer filter is a semantic model of visibility. Production access control, authentication, cryptographic proofs, unlinkability, directory adherence and proof that the vendor supplied a faithful historical record belong to the surrounding implementation. The directory's maximum-age rule is one design for a verification window. End-to-end enforcement of its advertised revocation bound also depends on accurate status publication. The module implements the AAF features exercised here. [AAF requirements](https://www.accountableagents.ai/paper.pdf#page=23)
