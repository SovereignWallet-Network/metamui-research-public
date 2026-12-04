# Proof Atlas inputs for the voting paper

This directory holds the inputs and receipts of the [Proof Atlas](https://github.com/ANRGUSC/proof-atlas) built for the paper. The built atlas is in [`../dist/`](../dist/): open `../dist/index.html` from a local clone. Its verification manifest is [`../dist/VERIFICATION.md`](../dist/VERIFICATION.md).

| File | Content |
|---|---|
| `claims.tex`, `claims.pdf` | the statements of the paper's nine results, in the order and with the numbers of the manuscript (version 2.7). The manuscript itself is unpublished and is not in this repository, so the atlas's Paper view shows these statements only. The atlas copies `claims.pdf` to `../dist/manuscript.pdf`; that file is this two-page excerpt, not the manuscript. |
| `reader.json` | per result: a plain-language summary and a proof sketch. These are explanations and are not machine-checked. |
| `evidence/<result>.json` | the audit receipt for a result: the checked theorem, the statement it must match, its axioms, the hashes of the Lean sources that were checked, the example showing that the hypotheses can hold, and the uses of default-valued operations in the definitions |
| `evidence/<result>.log` | the transcript of that audit |

## What the audit checks

For each of the seven results with a Lean proof, `audit_lean.py` of Proof Atlas 0.12.0 rebuilt the proof and checked that

1. the named declaration is a theorem whose type is exactly the named statement in `../lean/Statements/Claims.lean`;
2. nothing under `../lean/Statements/` imports a proof;
3. the theorem depends on no axiom other than `propext` and `Quot.sound`;
4. the named example proves the proposition that the audit derives from the statement's hypotheses.

Command, from the directory above this one, for Theorem 1 (the other results differ in the names):

```bash
python <proof-atlas>/build-proof-atlas/scripts/audit_lean.py lean Contracts/Paper.lean \
  MetaMUI.Voting.Claims.Theorem1 MetaMUI.Voting.theorem1 \
  --target Proofs.Voting --statements Statements \
  --witness MetaMUI.Voting.Witness.hyp_theorem1 --output atlas/evidence/thm-eligibility.json
```

## What is not done

- **Comparison with the paper's wording.** Proof Atlas asks for two independent readings of each result, one of the paper and one of the Lean statement, and a clause-by-clause comparison. This has not been done. The `scope` note of each result in `../project.json` records what the authors know the Lean statement to cover and to leave out; it is not that comparison.
- **Default-valued operations.** The audit lists two natural-number subtractions in the model's definitions and the atlas shows them as not assessed, because the assessment belongs to the comparison above. The scope section of [`../lean/README.md`](../lean/README.md) explains why neither is truncated in a reachable state.
- **Author review.** No review is recorded.
- **Verification on GitHub in the atlas's own format.** The atlas shows its checks as local. The repository's workflow rebuilds the proofs and checks their axioms on GitHub, and [`../audit/`](../audit/) holds a separate clean-room verification.
- **Propositions 2 and 3** have no Lean counterpart and are shown as open.
