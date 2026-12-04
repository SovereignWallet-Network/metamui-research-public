# Voting paper — artifacts

Artifacts for

> S. Yun and B. Krishnamachari, *Portable Tally Certificates for Identity-Bound Shareholder Voting* (manuscript, version 2.7, December 2026).

The manuscript is unpublished and is not part of this repository.

| Directory | Content |
|---|---|
| [`lean/`](lean/) | the Lean 4 development: model, statements, proofs and concrete instances |
| [`audit/`](audit/) | cLEANsheet audit reports for `lean/` |
| [`atlas/`](atlas/) | Proof Atlas inputs and audit receipts: the statements of the paper's results, and for each result the receipt of the check that the Lean theorem has exactly the stated type |
| [`dist/`](dist/) | the built Proof Atlas (static pages) and its verification manifest, [`dist/VERIFICATION.md`](dist/VERIFICATION.md) |

`project.json` and `import-review.json` are the Proof Atlas project records.

## Verification summary

- Seven of the paper's nine stated results have Lean proofs: Theorems 1 to 4, Corollaries 1 and 2, and Proposition 1. Each is proved with exactly the type of its statement in `lean/Statements/Claims.lean`, using only the standard axioms `propext` and `Quot.sound`, and each has a checked example showing that its hypotheses can hold.
- Propositions 2 and 3 have no Lean counterpart. The paper presents the first as an informal argument and the second as a specification that the implementation does not produce.
- The Lean statements are about a model of the protocol. What each statement covers of the paper's wording, and what it leaves to the paper's assumptions, is recorded per result in the atlas and in [`lean/README.md`](lean/README.md).
- Not done: an independent clause-by-clause comparison of each Lean statement with the paper's wording, and author review. The atlas shows both as pending.
- The directory `lean/` is kept exactly as it was audited (commit `c74b6f1`). Its README and comments name version 2.4 of the manuscript and use the theorem titles of that draft. The Lean statements are unchanged since then. The current manuscript rewords Theorems 1 and 3, Corollary 1 and Propositions 1 and 3; `atlas/claims.tex` holds the current wording, and the atlas records per result what the Lean statement covers of it.

## Reproducing the checks

```bash
cd lean
lake build
lake env lean scripts/CheckAxioms.lean
```

The toolchain is pinned in `lean/lean-toolchain` (Lean 4.22.0); there are no dependencies. The same steps run in GitHub Actions (`.github/workflows/voting-lean.yml` at the repository root).

To open the atlas, clone the repository and open `dist/index.html` in a browser. It is not hosted as a website.

## Use of AI tools

The Lean proofs and this atlas are AI-assisted: large language model tools were used to help write and check the proofs, to write the plain-language summaries and proof sketches in the atlas, and to prepare this repository. Every theorem is checked by the Lean kernel. The summaries and sketches are explanations and are not machine-checked. The authors take responsibility for the statements and for their correspondence with the paper.

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
