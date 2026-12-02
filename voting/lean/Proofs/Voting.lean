/-
  MetaMUI Voting — proofs of Theorems 1–3, Corollary 1 and Proposition 1
  (Lean 4.22.0, core library only).

  The statements proved here are fixed in `Statements/Claims.lean`. The theorems named
  `theorem1`, `corollary1`, `theorem2`, `proposition1` and `theorem3` have exactly those
  statements as their types; the theorems before them are their parts.
-/
import Statements.Claims
import Proofs.Lemmas

namespace MetaMUI.Voting

/-! ## Theorem 1, Corollary 1, Theorem 2, Proposition 1 -/

theorem thm1_eligibility (p : Params) {s : State} (h : Reachable p s) :
    (∀ d c, s.ballot d = some c → d ∈ p.roll) ∧
    s.stored .yes + s.stored .no + s.stored .abstain ≤ Omega p := by
  have hi := inv_reachable p h
  refine ⟨hi.eligible, ?_⟩
  have := tally_sum_le_total p.w s.ballot p.roll
  rw [hi.recompute .yes, hi.recompute .no, hi.recompute .abstain]
  exact this

theorem cor1_rebind (s : State) (d : DID) (k : Key) :
    (rebindEffect s d k).ballot = s.ballot ∧ (rebindEffect s d k).stored = s.stored ∧
    (rebindEffect s d k).status = s.status ∧ (rebindEffect s d k).executed = s.executed :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem thm2_recompute (p : Params) {s : State} (h : Reachable p s) (c : Choice) :
    s.stored c = tallyOf p.w s.ballot c p.roll :=
  (inv_reachable p h).recompute c

/-- After an accepted ballot the holder's effective choice is the new one. -/
theorem prop1_override (p : Params) (s : State) (d : DID) (c : Choice) (r : Nat) :
    (castEffect p s d c r).ballot d = some c := by
  simp [castEffect, upd_same]

/-- A stale revision is not accepted: `cast` requires a strictly higher revision. -/
theorem stale_revision_refused (p : Params) (s : State) (d : DID) (r : Nat) (k : Key)
    (hstale : r ≤ s.rev d) : ¬ CastEnabled p s d r k := by
  intro h
  have := h.2.2.2.2
  omega

/-! ## Theorem 3 -/

/-- **Theorem 3 (a), what a close does.** An enabled close in a reachable state closes the
    agenda and executes the action exactly when the rule holds, with an exact debit. -/
theorem thm3_close (p : Params) {s : State} (h : Reachable p s) (hc : CloseEnabled p s) :
    (closeEffect p s).status = .closed ∧ (closeEffect p s).executed = passes p s ∧
    (passes p s = true →
      (closeEffect p s).paid = p.amount ∧ (closeEffect p s).balance + p.amount = s.balance) ∧
    (passes p s = false →
      (closeEffect p s).paid = 0 ∧ (closeEffect p s).balance = s.balance) := by
  have hi := inv_reachable p h
  obtain ⟨hopen, _, _, hfund⟩ := hc
  obtain ⟨hexec, hpaid⟩ := open_not_executed p hi hopen
  cases hp : passes p s with
  | true =>
      have hle := hfund hp
      have hce : closeEffect p s = execState p s := by simp [closeEffect, hp]
      rw [hce]
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro _; exact ⟨rfl, by simp [execState]; omega⟩
      · intro hf; cases hf
  | false =>
      have hce : closeEffect p s = { s with status := .closed } := by simp [closeEffect, hp]
      rw [hce]
      refine ⟨rfl, hexec, ?_, ?_⟩
      · intro ht; cases ht
      · intro _; exact ⟨hpaid, rfl⟩

/-- **Theorem 3 (b), safety.** An executed action implies a closed agenda, a satisfied rule and
    the fixed amount paid. -/
theorem thm3_safety (p : Params) {s : State} (h : Reachable p s) (hx : s.executed = true) :
    s.status = .closed ∧ passes p s = true ∧ s.paid = p.amount :=
  (inv_reachable p h).exec_sound hx

/-- **Theorem 3 (c), no alternative path.** Only an enabled close can change the execution flag
    or the amount paid. -/
theorem thm3_no_alternative (p : Params) {s s' : State} (hs : Step p s s')
    (hne : s'.executed ≠ s.executed ∨ s'.paid ≠ s.paid) :
    CloseEnabled p s ∧ s' = closeEffect p s := by
  cases hs with
  | cast d c r k h => simp [castEffect] at hne
  | rebind d k => simp [rebindEffect] at hne
  | tick t h => simp at hne
  | deposit n => simp at hne
  | close h => exact ⟨h, rfl⟩

/-- **Theorem 3 (d), immutability.** After the close, ballots, tally, status, execution flag and
    payment do not change. -/
theorem closed_immutable (p : Params) {s s' : State} (hs : Step p s s')
    (hc : s.status = .closed) :
    s'.ballot = s.ballot ∧ s'.stored = s.stored ∧ s'.status = .closed ∧
    s'.executed = s.executed ∧ s'.paid = s.paid := by
  cases hs with
  | cast d c r k h => have h1 := h.1; rw [hc] at h1; cases h1
  | rebind d k => exact ⟨rfl, rfl, hc, rfl, rfl⟩
  | tick t h => exact ⟨rfl, rfl, hc, rfl, rfl⟩
  | deposit n => exact ⟨rfl, rfl, hc, rfl, rfl⟩
  | close h => have h1 := h.1; rw [hc] at h1; cases h1

/-- **Theorem 3 (e), the close is available.** In a reachable open state at or after the end
    time the close is enabled once the balance covers the payment of a passing resolution. -/
theorem thm3_no_omission (p : Params) {s : State} (h : Reachable p s)
    (hopen : s.status = .opened) (htime : p.tEnd ≤ s.now)
    (hfund : passes p s = true → p.amount ≤ s.balance) : CloseEnabled p s :=
  ⟨hopen, htime, (inv_reachable p h).recompute, hfund⟩

/-- **Theorem 3 (e), funding.** A deposit of the fixed amount always enables the close. -/
theorem thm3_fundable (p : Params) {s : State} (h : Reachable p s)
    (hopen : s.status = .opened) (htime : p.tEnd ≤ s.now) :
    ∃ n, CloseEnabled p { s with balance := s.balance + n } :=
  ⟨p.amount, hopen, htime, (inv_reachable p h).recompute, fun _ => Nat.le_add_left _ _⟩

/-- The close either performs the whole action (flag and payment) or none of it. -/
theorem thm3_atomic (p : Params) (s : State) :
    ((closeEffect p s).executed = true ∧ (closeEffect p s).paid = p.amount) ∨
    ((closeEffect p s).executed = s.executed ∧ (closeEffect p s).paid = s.paid) := by
  unfold closeEffect
  split
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩

/-! ## The results as stated in `Statements/Claims.lean` -/

theorem theorem1 : Claims.Theorem1 := fun p _ h => thm1_eligibility p h

theorem corollary1 : Claims.Corollary1 := cor1_rebind

theorem theorem2 : Claims.Theorem2 := fun p _ h c => thm2_recompute p h c

theorem proposition1 : Claims.Proposition1 :=
  ⟨prop1_override, fun p s d r k h => stale_revision_refused p s d r k h⟩

theorem theorem3 : Claims.Theorem3 :=
  ⟨fun p _ h hc => thm3_close p h hc,
   fun p _ h hx => thm3_safety p h hx,
   fun p _ _ hs hne => thm3_no_alternative p hs hne,
   fun p _ _ hs hc => closed_immutable p hs hc,
   fun p _ h hopen htime =>
     ⟨fun hfund => thm3_no_omission p h hopen htime hfund, thm3_fundable p h hopen htime⟩⟩

end MetaMUI.Voting
