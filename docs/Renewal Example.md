# Domain renewal example: attribution and reliance

Run `lake exe charter renewal` for the revoked domain-renewal example. [The general law library](https://github.com/Coeternal-LLC/law-dsl/blob/b3abaee45d76f5871b66061d8d35b9aea2df00aa/Law/Library/Attribution.lean) holds identified assertions and the common reliance rule. [The AAF module](https://github.com/Coeternal-LLC/law-dsl/blob/b3abaee45d76f5871b66061d8d35b9aea2df00aa/Law/Modules/AAF.lean) supplies registration, verification and escrow conditions. [The proposed Coeternal rules](../Charter/Renewal.lean) supply the parties, evidence questions and governing terms. [The two dossiers and checks](../Charter/RenewalChecks.lean) use fictional documents.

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
