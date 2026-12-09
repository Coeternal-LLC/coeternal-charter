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

## Interpretation boundaries

The common vocabulary is narrow. A motion identifier represents the underlying instrument or transaction, and its payload distinguishes the manager, action or delegated task. External intake must bind those identifiers correctly. An executed instrument receipt attests to execution of the **specific modeled text**. A receipt for any agreement bearing a similar title is insufficient. No real receipts ship in this package.

The edition is chosen explicitly. Launch conditions include the documentary handover and the relevant executed agreement. Full title history, competing editions, every condition of an actual transfer, and authentication of office signatures remain outside the model. The generic signing-recognition and Creator agency instruments are places for an actual documentary basis. No such texts were located in the diagnostic.

The duty workflow demonstrates identified discharge. Waiver, release and reparation require future substantive provisions. The asset schedule transcribes the diagnostic's ownership allocations and leaves unknown title open. The model checks the overflow threshold against combined cash and crypto valuations and holds distribution until title is settled; it does not operate the sweep. The court and EIN entries report the local model's attribution. They are not independent conclusions about external law.

## Further reading

* [Domain renewal example](docs/Renewal%20Example.md): attribution, reliance and the AAF module, run with `lake exe charter renewal`
* [Director office review, 8 December 2026](docs/2026-12-08%20Director%20Office%20Review.md): how the Go office work relates to the charter
