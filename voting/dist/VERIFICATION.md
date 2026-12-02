# Formal Verification Manifest — Identity-Bound Shareholder Voting with Portable Tally Certificates and a Model of Bound Execution

- **Edition:** Manuscript, version 2.4 (unpublished); statements only
- **Authors:** Seokgu Yun, Bhaskar Krishnamachari
- **Resolution profile:** `thorough`
- **Proof Atlas URL:** Local-only (not publicly hosted)
- **Verification tier:** Local Lean audit (`lean_ci`: `not configured`, `lean_ci_level`: `standard`)

## Verification Summary

| Category | Total | Unconditionally closed | Conditional | Subproofs checked | Open | With witness | Needs confirmation | Machine verified (CI) | Author reviewed |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Headline results | 9 | 7 | 0 | 0 | 2 | 7/9 | 0 | 0/9 | 0/9 |
| Supporting results | 0 | 0 | 0 | 0 | 0 | 0/0 | 0 | 0/0 | 0/0 |
| **All stated results** | 9 | 7 | 0 | 0 | 2 | 7/9 | 0 | 0/9 | 0/9 |

## Active Scope Caveats

None recorded across currently compared claims.

## Open Shortcomings & Refinement Backlog

### P4: Missing hypothesis witnesses and unresolved default-value flags (4)

- **Theorem 1** (`thm:eligibility`) — unresolved default-value flags: `HSub.hSub` in `MetaMUI.Voting.castEffect` [not assessed], `HSub.hSub` in `MetaMUI.Voting.execState` [not assessed]. *Next:* Resolve 2 default-value flag(s).
- **Theorem 2** (`thm:recompute`) — unresolved default-value flags: `HSub.hSub` in `MetaMUI.Voting.castEffect` [not assessed], `HSub.hSub` in `MetaMUI.Voting.execState` [not assessed]. *Next:* Resolve 2 default-value flag(s).
- **Proposition 1** (`prop:correction`) — unresolved default-value flags: `HSub.hSub` in `MetaMUI.Voting.castEffect` [not assessed]. *Next:* Resolve 1 default-value flag(s).
- **Theorem 3** (`thm:execution`) — unresolved default-value flags: `HSub.hSub` in `MetaMUI.Voting.castEffect` [not assessed], `HSub.hSub` in `MetaMUI.Voting.execState` [not assessed]. *Next:* Resolve 2 default-value flag(s).

## Pinned Environment & Statement Digests

- **Lean toolchain:** `leanprover/lean4:v4.22.0`
- **Mathlib commit:** Not recorded
- **Third-party external packages:** None
- **Aggregate axiom profile:** Standard Lean axioms (Quot.sound, propext)
- **Aggregate statement digest (SHA-256):** `5d0ac538cd0fcfb5d68f47d4b013d29519cfc6ce159f9ae5eab3170e0a51af01`
- **Pinned `Statements/` files:** `lean/Statements/Certificate.lean` (`62d28f069d63`), `lean/Statements/Claims.lean` (`fb48efda6f93`), `lean/Statements/Model.lean` (`1f5b76f02e05`)

| Claim | Tier | Resolution | Declaration | Axiom profile | Witness | Statement SHA-256 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Theorem 1 (`thm:eligibility`) | headline | Unconditionally closed | `MetaMUI.Voting.theorem1` | Standard Lean axioms (Quot.sound, propext) | `MetaMUI.Voting.Witness.hyp_theorem1` | `6901d5337522` |
| Corollary 1 (`cor:rebind`) | headline | Unconditionally closed | `MetaMUI.Voting.corollary1` | Constructive (0 axioms) | `MetaMUI.Voting.Witness.hyp_corollary1` | `f2e52356a4b5` |
| Theorem 2 (`thm:recompute`) | headline | Unconditionally closed | `MetaMUI.Voting.theorem2` | Standard Lean axioms (Quot.sound, propext) | `MetaMUI.Voting.Witness.hyp_theorem2` | `dabdb3820290` |
| Proposition 1 (`prop:correction`) | headline | Unconditionally closed | `MetaMUI.Voting.proposition1` | Standard Lean axioms (Quot.sound, propext) | `MetaMUI.Voting.Witness.hyp_proposition1` | `58fe463b4665` |
| Theorem 3 (`thm:execution`) | headline | Unconditionally closed | `MetaMUI.Voting.theorem3` | Standard Lean axioms (Quot.sound, propext) | `MetaMUI.Voting.Witness.hyp_theorem3` | `1c0ca9d59e3f` |
| Proposition 2 (`prop:residual`) | headline | Open | — | — | Missing | — |
| Theorem 4 (`thm:certificate`) | headline | Unconditionally closed | `MetaMUI.Voting.Certificate.theorem4` | Standard Lean axioms (Quot.sound, propext) | `MetaMUI.Voting.Witness.hyp_theorem4` | `9f4bcc99e3f9` |
| Corollary 2 (`cor:agreement`) | headline | Unconditionally closed | `MetaMUI.Voting.Certificate.corollary2` | Standard Lean axioms (Quot.sound, propext) | `MetaMUI.Voting.Witness.hyp_corollary2` | `0ac246131737` |
| Proposition 3 (`prop:full`) | headline | Open | — | — | Missing | — |

## Proof Size & Distillation Metrics

| Claim | Checked Lean LoC | Reachable local defs | Reachable local theorems | Distillation |
| :--- | :---: | :---: | :---: | :--- |
| Theorem 1 (`thm:eligibility`) | 371 | 46 | 20 | — |
| Corollary 1 (`cor:rebind`) | 243 | 16 | 1 | — |
| Theorem 2 (`thm:recompute`) | 371 | 45 | 18 | — |
| Proposition 1 (`prop:correction`) | 371 | 26 | 4 | — |
| Theorem 3 (`thm:execution`) | 371 | 45 | 23 | — |
| Theorem 4 (`thm:certificate`) | 167 | 26 | 2 | — |
| Corollary 2 (`cor:agreement`) | 167 | 26 | 2 | — |

## Paste-Ready LaTeX Snippet

```latex
\paragraph{Formal Verification and Scope.}
We formalized results from this manuscript in Lean~4 using Proof Atlas: 7/9 headline results unconditionally closed, 2 open. Current Lean checks were audited locally (no GitHub Actions CI verification receipt is attached to this revision). No non-agreeing formalization scope caveats are recorded across compared statements. Deferred checks and open refinement items: 7 unresolved Lean default-value flags (Theorem 1, Theorem 2, Proposition 1, Theorem 3). Pinned verification artifacts: Lean toolchain \texttt{leanprover/lean4:v4.22.0}; axiom profile: Standard Lean axioms (Quot.sound, propext); statement digest \texttt{5d0ac538cd0f}. The Proof Atlas is currently maintained locally. Plain-English and structured explanations, as well as any external numerical scripts, are outside Lean's kernel check.
```
