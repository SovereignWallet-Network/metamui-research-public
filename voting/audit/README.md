# Audit of the voting paper's Lean development

This directory holds the reports of [cLEANsheet](https://github.com/ANRGUSC/cLEANsheet), a deterministic auditor for Lean 4 repositories that uses no language model. It audits `voting/lean/`.

## Static audit

| | |
|---|---|
| Report | [`cleansheet-static.json`](cleansheet-static.json) |
| Tool | cLEANsheet 2.8.0, rubric 1.0.0 (checkout `ddde433`) |
| Audited commit | `6ab83d42b80d656104f08b950d3c06f1c28947d9`, subdirectory `voting/lean` |
| Date | 2 December 2026 |
| Result | **cLEANsheet Static Gold** |

The static audit reads the sources and does not run `lake build`. A later commit that changes `voting/lean/` needs a new audit.

The tool's public web application (version 2.9.0 on 2 December 2026) reports the same tier for commit `16ec29e`, which differs from the audited commit only outside `voting/lean/`: [open the audit](https://anrgusc.github.io/cLEANsheet/?repo=SovereignWallet-Network%2Fmetamui-research-public&ref=16ec29e7a23347126bff9f0e81c3552fd28f1477&subdir=voting%2Flean).

Command, from a checkout of the tool with its command-line interface built (`npm ci && npm run build:cli`):

```bash
node dist-cli/cleansheet-cli.mjs static <this-repository> --subdir voting/lean \
  --owner SovereignWallet-Network --repo metamui-research-public --out cleansheet-static.json
```

### Categories

| Category | Status |
|---|---|
| 1. Soundness and trusted computing base | Pass: no `sorry`, `admit`, custom axiom or `native_decide`; 19 `#print axioms` checks |
| 2. Metaprogramming and specification integrity | Pass |
| 3. Build reproducibility and packaging | Pass: pinned toolchain, Lake manifest, default targets, CI running `lake build` |
| 4. Semantic grounding and authoring paradigm | Warn (see below) |
| 5. Scale, modularity and proof bloat | Pass: 552 non-empty lines in 3 files |
| 6. Provenance, scope and manuscript alignment | Pass: correspondence table, scope note, licence, AI disclosure |

### Open findings

- **Warning, authoring paradigm.** The statements are not linked to the manuscript by a machine-checked specification or blueprint; the correspondence is the table in [`../lean/README.md`](../lean/README.md), which a reader checks by hand.
- **Information, default values.** One truncated natural-number subtraction is reported, in `castEffect` (line 143 of `MetaMUIVoting.lean`). The scope section of [`../lean/README.md`](../lean/README.md) explains why nothing is truncated there in a reachable state, and names a second subtraction, in `execState`, that the model does not guard.
- **Information, core model.** The development uses the Lean core library without Mathlib, as is usual for a protocol model.

## Not yet done

The clean-room kernel verification of cLEANsheet (an offline `lake build` with an axiom check, attested on a GitHub-hosted runner) has not been run. The build and the axiom check of this repository's own workflow are the evidence available so far.
