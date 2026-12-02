# MetaMUI Voting — Lean 4 proofs

Machine-checked model for the paper

> S. Yun and B. Krishnamachari, *Identity-Bound Shareholder Voting with Portable Tally Certificates and a Model of Bound Execution* (manuscript, version 2.3, December 2026).

This directory is a Lake project with two Lean files and no dependency beyond the Lean core library (no Mathlib):

| File | Content | Size |
|---|---|---|
| `MetaMUIVoting.lean` | the model and the theorems that the paper cites | 461 lines, 24 theorems |
| `MetaMUIVotingWitness.lean` | concrete instances showing that the hypotheses of those theorems can hold together | 160 lines, 13 theorems |

Neither file contains `sorry` or a custom axiom.

## Build

```bash
lake build
lake env lean scripts/CheckAxioms.lean
```

The toolchain is pinned in `lean-toolchain` (Lean 4.22.0). The second command prints the axioms behind every result that the paper cites and behind the concrete instances; the expected axioms are none, `propext`, or `propext` and `Quot.sound`. GitHub Actions runs both steps on every push to this directory (`.github/workflows/voting-lean.yml` at the repository root).

## Paper results and Lean declarations

All names are in the namespace `MetaMUI.Voting`. Section numbers are those of the long version of the manuscript.

| Paper (v2.3) | Statement | Lean declaration |
|---|---|---|
| Theorem 1 | Eligibility and uniqueness of effective named ballots | `thm1_eligibility` |
| Corollary 1 | Keys and weight are separate | `cor1_rebind` |
| Theorem 2 | Recomputation in named voting | `inv_step`, `inv_reachable`, `thm2_recompute` |
| Proposition 1 | Correction after unauthorised use of a key | `prop1_override`, `stale_revision_refused` |
| Theorem 3 | Atomic execution in the model | `thm3_safety`, `thm3_no_omission`, `thm3_no_alternative`, `thm3_atomic`, `closed_immutable` |
| Theorem 4 | Soundness of the summary certificate | `Certificate.thm4_soundness` |
| Corollary 2 | Agreement at one commitment | `Certificate.cor2_unique` |
| Section 7.4 | A commitment signed for another chain is refused | `Certificate.other_chain_refused` |

The remaining theorems of `MetaMUIVoting.lean` are supporting lemmas about ballot maps and tallies (`upd_same`, `upd_other`, `tally_upd_notin`, `tally_upd_in`, `contrib_le_tally`, `contrib_sum_le`, `tally_sum_le_total`, `tallyOf_none`, `inv_init`).

Results of the paper without a Lean counterpart: the remark on late ballots, Proposition 2 (residual trust, an informal argument over the other results) and Proposition 3 (the full certificate, which the implementation does not produce).

## Concrete instances

`MetaMUIVotingWitness.lean` is not cited by the paper. It guards against theorems that hold only because their hypotheses are never satisfied. All names are in `MetaMUI.Voting.Witness`.

| Declaration | What it exhibits |
|---|---|
| `witness_passing_close` | a reachable closed state, after a revised ballot and a key replacement, in which the action was executed and the fixed amount paid (80 for, 0 against, of 100 eligible) |
| `witness_defeated_close` | a reachable closed state in which the rule failed (30 for, 50 against), nothing was executed and nothing paid |
| `Certificate.witness_certificate_accepted` | an instance in which the three soundness hypotheses of Theorem 4 hold and the reader accepts a certificate |
| `Certificate.witness_certificate_conclusion` | Theorem 4 applied to that certificate |

## Scope and limitations

- This is a model of the protocol, not of the Rust implementation. The implementation is evaluated separately in the paper and its source is not part of this repository.
- Named voting is modelled as a state machine with five transitions: cast, rebind, tick, deposit and close. The designated action of the execution model is a fixed payment from the organisation's balance.
- Signatures, the finality rule and inclusion proofs are not proved. They enter as guards and hypotheses: `hkey` (a ballot is signed under a key held for the DID), `sig_sound` (a quorum signature implies finality), `proofA_sound` and `proofT_sound` (an inclusion proof binds a row to a state root).
- The certificate theorem is about the agenda key that the certificate names. Comparing that key with the agenda a reader expects, and the comparisons of times, close block and eligible totals made by the implemented verifier, are outside the model.
- Timely delivery of ballots, cross-chain import of the snapshot and of keys, and consensus liveness are outside the model.
- Natural-number subtraction in Lean stops at zero, and the model uses it in two places. In `castEffect` the stored tally is reduced by the holder's previous contribution; `contrib_le_tally` shows that this contribution never exceeds the stored tally under the invariant, so nothing is truncated in a reachable state. In `execState` the organisation's balance is reduced by the payment, and the model does not require the balance to cover it: with a smaller balance the modelled balance becomes zero while `paid` records the full amount. The theorems are about the execution flag and the recorded payment. They make no statement about the balance.

## Use of AI tools

These proofs are AI-assisted: large language model tools were used to help write and check them. Every theorem is checked by the Lean kernel; the authors take responsibility for the statements and for their correspondence with the paper.
