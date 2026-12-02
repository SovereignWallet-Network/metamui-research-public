# Audit of the voting paper's Lean development

This directory records the audit of `voting/lean/` by [cLEANsheet](https://github.com/ANRGUSC/cLEANsheet), a deterministic auditor for Lean 4 repositories that uses no language model.

## Result

| | |
|---|---|
| Result | **cLEANsheet Verified Gold** |
| Audited commit | `c74b6f1a83dbcc2c36ab743f25e2666c1690374a`, subdirectory `voting/lean` |
| Date | 2 December 2026 |
| Public record | [audit page for this commit](https://anrgusc.github.io/cLEANsheet/?repo=SovereignWallet-Network%2Fmetamui-research-public&ref=c74b6f1a83dbcc2c36ab743f25e2666c1690374a&subdir=voting%2Flean) (cLEANsheet 2.9.0, rubric 1.0.0) |
| Static report in this directory | [`cleansheet-static.json`](cleansheet-static.json) (command-line interface of cLEANsheet 2.8.0) |

Verified Gold has two steps.

1. **Static audit.** Six categories of source checks, without building: Static Gold.
2. **Clean-room kernel verification.** On a GitHub-hosted runner of the tool's shared verifier, with the network disabled, `lake build` rebuilt the project and `Lean.collectAxioms` audited every theorem: the build passed and all 68 theorems depend on the standard Lean axioms only. The run is attested with Sigstore; the audit page links to it.

An earlier commit, `f1be7a2`, received the same result before the files for the proof atlas were added.

A later commit that changes `voting/lean/` needs a new audit.

### Static categories

| Category | Status |
|---|---|
| 1. Soundness and trusted computing base | Pass: no `sorry`, `admit`, custom axiom or `native_decide`; 35 `#print axioms` checks |
| 2. Metaprogramming and specification integrity | Pass |
| 3. Build reproducibility and packaging | Pass: pinned toolchain, Lake manifest, default targets, CI running `lake build` |
| 4. Semantic grounding and authoring paradigm | Warn (see below) |
| 5. Scale, modularity and proof bloat | Pass: 890 non-empty lines in 13 files |
| 6. Provenance, scope and manuscript alignment | Pass: correspondence table, scope note, licence, AI disclosure |

### Open findings

- **Warning, authoring paradigm.** The tool does not find a machine-checked link between the statements and the manuscript. The statements are separated from the proofs (`Statements/`), and the proof atlas in [`../atlas/`](../atlas/) records for each result that the proved theorem has exactly the stated type; whether each Lean statement says what the paper says is still checked by a reader, with the table in [`../lean/README.md`](../lean/README.md).
- **Information, default values.** Natural-number subtraction is used in `castEffect` and `execState`. The scope section of [`../lean/README.md`](../lean/README.md) explains why neither is truncated in a reachable state.
- **Information, core model.** The development uses the Lean core library without Mathlib, as is usual for a protocol model.

## Reproducing the static audit

From a checkout of the tool with its command-line interface built (`npm ci && npm run build:cli`):

```bash
node dist-cli/cleansheet-cli.mjs static <this-repository> --subdir voting/lean \
  --owner SovereignWallet-Network --repo metamui-research-public --out cleansheet-static.json
```

The clean-room verification is started from the audit page ("Continue to Step 2"); it needs a GitHub sign-in that requests public data only.
