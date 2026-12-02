/-
  MetaMUI Voting — supporting lemmas and the reachability invariant
  (Lean 4.22.0, core library only).
-/
import Statements.Model

namespace MetaMUI.Voting

/-! ## 1. Ballot maps and tallies -/

theorem upd_same (b : DID → Option Choice) (d : DID) (x : Option Choice) : upd b d x d = x := by
  simp [upd]

theorem upd_other (b : DID → Option Choice) {d e : DID} (x : Option Choice) (h : e ≠ d) :
    upd b d x e = b e := by
  simp [upd, h]

theorem tally_upd_notin (w : DID → Nat) (b : DID → Option Choice) (c : Choice) (d : DID)
    (x : Option Choice) : ∀ l : List DID, d ∉ l → tallyOf w (upd b d x) c l = tallyOf w b c l
  | [], _ => rfl
  | e :: es, h => by
      have he : e ≠ d := fun heq => h (by simp [heq])
      have hes : d ∉ es := fun hm => h (List.mem_cons_of_mem _ hm)
      simp [tallyOf, upd_other b x he, tally_upd_notin w b c d x es hes]

/-- Re-voting changes the recomputed tally by exactly the holder's own contribution. -/
theorem tally_upd_in (w : DID → Nat) (b : DID → Option Choice) (c : Choice) (d : DID)
    (x : Option Choice) :
    ∀ l : List DID, l.Nodup → d ∈ l →
      tallyOf w (upd b d x) c l + contrib (w d) (b d) c
        = tallyOf w b c l + contrib (w d) x c
  | [], _, h => by simp at h
  | e :: es, hnd, hmem => by
      have hnd' := List.nodup_cons.mp hnd
      by_cases hde : e = d
      · subst hde
        have := tally_upd_notin w b c e x es hnd'.1
        simp [tallyOf, upd_same, this]
        omega
      · have hin : d ∈ es := by
          cases List.mem_cons.mp hmem with
          | inl h => exact absurd h.symm hde
          | inr h => exact h
        have ih := tally_upd_in w b c d x es hnd'.2 hin
        simp [tallyOf, upd_other b x hde]
        omega

/-- A holder's contribution never exceeds the tally it is part of. This is why the subtraction
    in `castEffect` is not truncated in a state that satisfies the invariant. -/
theorem contrib_le_tally (w : DID → Nat) (b : DID → Option Choice) (c : Choice) (d : DID) :
    ∀ l : List DID, d ∈ l → contrib (w d) (b d) c ≤ tallyOf w b c l
  | [], h => by simp at h
  | e :: es, h => by
      cases List.mem_cons.mp h with
      | inl heq => subst heq; simp [tallyOf]
      | inr hin =>
          have := contrib_le_tally w b c d es hin
          simp [tallyOf]; omega

theorem contrib_sum_le (w : Nat) (b : Option Choice) :
    contrib w b .yes + contrib w b .no + contrib w b .abstain ≤ w := by
  cases b with
  | none => simp [contrib]
  | some c => cases c <;> simp [contrib]

/-- No choice, and not even all three together, can exceed the eligible total. -/
theorem tally_sum_le_total (w : DID → Nat) (b : DID → Option Choice) :
    ∀ l : List DID,
      tallyOf w b .yes l + tallyOf w b .no l + tallyOf w b .abstain l ≤ total w l
  | [] => by simp [tallyOf, total]
  | d :: ds => by
      have h1 := contrib_sum_le (w d) (b d)
      have h2 := tally_sum_le_total w b ds
      simp [tallyOf, total]; omega

theorem tallyOf_none (w : DID → Nat) (c : Choice) :
    ∀ l : List DID, tallyOf w (fun _ => none) c l = 0
  | [] => rfl
  | _ :: ds => by simp [tallyOf, contrib, tallyOf_none w c ds]

/-! ## 2. The invariant carried by every reachable state -/

structure Inv (p : Params) (s : State) : Prop where
  recompute : ∀ c, s.stored c = tallyOf p.w s.ballot c p.roll
  eligible : ∀ d c, s.ballot d = some c → d ∈ p.roll
  exec_sound : s.executed = true → s.status = .closed ∧ passes p s = true ∧ s.paid = p.amount
  no_exec : s.executed = false → s.paid = 0
  closed_exec : s.status = .closed → s.executed = passes p s

/-- In an open state that satisfies the invariant nothing has been executed or paid. -/
theorem open_not_executed (p : Params) {s : State} (hi : Inv p s) (hopen : s.status = .opened) :
    s.executed = false ∧ s.paid = 0 := by
  have hexec : s.executed = false := by
    cases hx : s.executed with
    | false => rfl
    | true => have := (hi.exec_sound hx).1; rw [hopen] at this; cases this
  exact ⟨hexec, hi.no_exec hexec⟩

theorem inv_init (p : Params) (key : DID → Key) (balance : Nat) : Inv p (init key balance) where
  recompute := by intro c; simp [init, tallyOf_none]
  eligible := by intro d c h; simp [init] at h
  exec_sound := by intro h; simp [init] at h
  no_exec := by intro _; rfl
  closed_exec := by intro h; simp [init] at h

theorem inv_step (p : Params) {s s' : State} (hi : Inv p s) (hs : Step p s s') : Inv p s' := by
  cases hs with
  | cast d c r k h =>
      obtain ⟨hopen, _, hroll, _, _⟩ := h
      have hstored : ∀ c', (castEffect p s d c r).stored c'
          = tallyOf p.w (upd s.ballot d (some c)) c' p.roll := by
        intro c'
        have h1 := tally_upd_in p.w s.ballot c' d (some c) p.roll p.nodup hroll
        have h2 := contrib_le_tally p.w s.ballot c' d p.roll hroll
        have h3 := hi.recompute c'
        simp [castEffect]
        omega
      have hexec : s.executed = false := (open_not_executed p hi hopen).1
      refine ⟨hstored, ?_, ?_, ?_, ?_⟩
      · intro e c' h
        by_cases hed : e = d
        · subst hed; exact hroll
        · have : (castEffect p s d c r).ballot e = s.ballot e := by
            simp [castEffect, upd_other s.ballot (some c) hed]
          rw [this] at h; exact hi.eligible e c' h
      · intro h; simp [castEffect, hexec] at h
      · intro _; simpa [castEffect] using hi.no_exec hexec
      · intro h; simp [castEffect, hopen] at h
  | rebind d k => exact ⟨hi.recompute, hi.eligible, hi.exec_sound, hi.no_exec, hi.closed_exec⟩
  | tick t h => exact ⟨hi.recompute, hi.eligible, hi.exec_sound, hi.no_exec, hi.closed_exec⟩
  | deposit n => exact ⟨hi.recompute, hi.eligible, hi.exec_sound, hi.no_exec, hi.closed_exec⟩
  | close h =>
      obtain ⟨hopen, _, _, _⟩ := h
      have hexec : s.executed = false := (open_not_executed p hi hopen).1
      by_cases hp : passes p s = true
      · have hce : closeEffect p s = execState p s := by simp [closeEffect, hp]
        rw [hce]
        unfold execState
        refine ⟨hi.recompute, hi.eligible, ?_, ?_, ?_⟩
        · intro _; exact ⟨rfl, by simpa [passes] using hp, rfl⟩
        · intro h; simp at h
        · intro _; simpa [passes] using hp.symm
      · have hpf : passes p s = false := by simpa using hp
        have hce : closeEffect p s = { s with status := .closed } := by simp [closeEffect, hpf]
        rw [hce]
        refine ⟨hi.recompute, hi.eligible, ?_, ?_, ?_⟩
        · intro h; simp [hexec] at h
        · intro _; simpa using hi.no_exec hexec
        · intro _; simpa [passes, hexec] using hpf.symm

theorem inv_reachable (p : Params) {s : State} (h : Reachable p s) : Inv p s := by
  induction h with
  | init key balance => exact inv_init p key balance
  | step _ hs ih => exact inv_step p ih hs

end MetaMUI.Voting
