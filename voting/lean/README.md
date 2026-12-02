# MetaMUI Voting — Lean 4 proofs

Machine-checked model for the paper

> S. Yun and B. Krishnamachari, *Identity-Bound Shareholder Voting with Portable Tally Certificates and a Model of Bound Execution* (manuscript, version 2.4, December 2026).

This directory is a Lake project with no dependency beyond the Lean core library (no Mathlib). Statements and proofs are in separate libraries, so that a proof cannot change what it proves: nothing under `Statements/` imports a proof.

| Library | Files | Content | Size |
|---|---|---|---|
| `Statements` | `Statements/Model.lean`, `Statements/Certificate.lean` | definitions: the voting state machine, the certificate and the reader's check | 198 lines |
| | `Statements/Claims.lean` | the paper's results, one `Prop` each | 117 lines, 7 statements |
| `Proofs` | `Proofs/Lemmas.lean`, `Proofs/Voting.lean`, `Proofs/Certificate.lean` | proofs of those statements | 374 lines, 34 theorems |
| `Examples` | `Examples/Witness.lean`, `Examples/Hypotheses.lean` | concrete instances, and for each result a proof that its hypotheses hold together on them | 286 lines, 26 theorems |

No file contains `sorry` or a custom axiom.

## Build

```bash
lake build
lake env lean scripts/CheckAxioms.lean
```

The toolchain is pinned in `lean-toolchain` (Lean 4.22.0). The second command prints the axioms behind every result of the paper, behind the parts that the paper's proof sketches name, and behind the concrete instances; the expected axioms are none, `propext`, or `propext` and `Quot.sound`. GitHub Actions runs both steps on every push to this directory (`.github/workflows/voting-lean.yml` at the repository root).

## Paper results and Lean declarations

The statement of each result is a definition in the namespace `MetaMUI.Voting.Claims`. The theorem in the third column has exactly that statement as its type. The parts are the theorems that the paper's proof sketches name; they are in `MetaMUI.Voting`. Section numbers are those of the long version of the manuscript.

| Paper (v2.4) | Statement (`Claims.`) | Proved by | Parts |
|---|---|---|---|
| Theorem 1, eligibility and uniqueness of effective named ballots | `Theorem1` | `theorem1` | `thm1_eligibility` |
| Corollary 1, keys and weight are separate | `Corollary1` | `corollary1` | `cor1_rebind` |
| Theorem 2, recomputation in named voting | `Theorem2` | `theorem2` | `inv_step`, `inv_reachable`, `thm2_recompute` |
| Proposition 1, correction after unauthorised use of a key | `Proposition1` | `proposition1` | `prop1_override`, `stale_revision_refused` |
| Theorem 3, atomic execution in the model | `Theorem3` | `theorem3` | `thm3_close`, `thm3_safety`, `thm3_no_alternative`, `closed_immutable`, `thm3_no_omission`, `thm3_fundable`, `thm3_atomic` |
| Theorem 4, soundness of the summary certificate | `Theorem4` | `Certificate.theorem4` | `Certificate.thm4_soundness` |
| Corollary 2, agreement at one commitment | `Corollary2` | `Certificate.corollary2` | `Certificate.cor2_unique` |
| Section 7.4, a commitment signed for another chain is refused | | `Certificate.other_chain_refused` | |

The remaining theorems of `Proofs/Lemmas.lean` are supporting lemmas about ballot maps and tallies and the invariant (`upd_same`, `upd_other`, `tally_upd_notin`, `tally_upd_in`, `contrib_le_tally`, `contrib_sum_le`, `tally_sum_le_total`, `tallyOf_none`, `open_not_executed`, `inv_init`).

Results of the paper without a Lean counterpart: the remark on late ballots, Proposition 2 (residual trust, an informal argument over the other results) and Proposition 3 (the full certificate, which the implementation does not produce).

## Concrete instances

`Examples/Witness.lean` guards against results that hold only because their hypotheses are never satisfied. It imports definitions only. All names are in `MetaMUI.Voting.Witness`.

| Declaration | What it exhibits |
|---|---|
| `witness_passing_close` | a reachable closed state, after a revised ballot and a key replacement, in which the action was executed, the fixed amount paid and the balance reduced by it (80 for, 0 against, of 100 eligible) |
| `witness_defeated_close` | a reachable closed state in which the rule failed (30 for, 50 against), nothing was executed, nothing paid and the balance unchanged |
| `witness_close_waits_for_funds` | a reachable open state with a passing resolution in which the close is not enabled because the balance does not cover the payment, and the same agenda closed and paid after a deposit |
| `Certificate.witness_certificate_accepted` | an instance in which the three soundness hypotheses of Theorem 4 hold and the reader accepts a certificate |

`Examples/Hypotheses.lean` then proves, for each of the seven results, that its hypotheses are satisfied together by these instances (`hyp_theorem1`, `hyp_corollary1`, `hyp_theorem2`, `hyp_proposition1`, `hyp_theorem3`, `hyp_theorem4`, `hyp_corollary2`). The form of each proposition is the one that the Proof Atlas audit derives from the statement.

`Contracts/Paper.lean` is the contract file of that audit. It imports the statements, the proofs and the examples and defines nothing; it is not a build target.

## Scope and limitations

- This is a model of the protocol, not of the Rust implementation. The implementation is evaluated separately in the paper and its source is not part of this repository.
- Named voting is modelled as a state machine with five transitions: cast, rebind, tick, deposit and close. The designated action of the execution model is a fixed payment from the organisation's balance.
- The close is enabled only if, when the rule holds, the balance covers the payment (`CloseEnabled`). A passing resolution on an underfunded organisation therefore stays open until a deposit arrives; `thm3_fundable` shows that some deposit always enables the close. The model has no transition that lowers the balance other than the payment itself.
- Signatures, the finality rule and inclusion proofs are not proved. They enter as guards and hypotheses: the conjunct `s.key d = k` of `CastEnabled` (a ballot is signed under a key held for the DID), and the hypotheses of `Claims.Theorem4` that a quorum signature implies finality and that an inclusion proof binds a row to a state root.
- The certificate theorem is about the agenda key that the certificate names. Comparing that key with the agenda a reader expects, and the comparisons of times, close block and eligible totals made by the implemented verifier, are outside the model.
- Timely delivery of ballots, cross-chain import of the snapshot and of keys, and consensus liveness are outside the model.
- Natural-number subtraction in Lean stops at zero, and the model uses it in two places. In `castEffect` the stored tally is reduced by the holder's previous contribution; `contrib_le_tally` shows that this contribution never exceeds the stored tally under the invariant. In `execState` the balance is reduced by the payment; `CloseEnabled` requires the balance to cover it, and `thm3_close` states the exact debit. Nothing is truncated in a reachable state.

## Use of AI tools

These proofs are AI-assisted: large language model tools were used to help write and check them. Every theorem is checked by the Lean kernel; the authors take responsibility for the statements and for their correspondence with the paper.
