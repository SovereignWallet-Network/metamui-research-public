/-
  MetaMUI Voting — concrete instances (Lean 4.22.0, core library only).

  The results in `Statements/Claims.lean` are stated under hypotheses: a reachable state, an
  enabled close, an executed action, an accepted certificate, sound signatures and inclusion
  proofs. This file exhibits concrete instances of each, so that none of those results is true
  only because its hypotheses can never hold together. It imports definitions only and no proof.
-/
import Statements.Model
import Statements.Certificate

namespace MetaMUI.Voting.Witness

open MetaMUI.Voting

/-! ## 1. A vote that passes, one that is defeated, and one that waits for funds -/

/-- Three holders with weights 50, 30 and 20, so Ω = 100. The vote ends at time 10, the rule is
    "more weight for than against", and the bound action is a payment of 7. -/
def p : Params where
  roll := [1, 2, 3]
  nodup := by decide
  w := fun d => if d = 1 then 50 else if d = 2 then 30 else if d = 3 then 20 else 0
  tEnd := 10
  rule := fun _ y n _ => decide (n < y)
  amount := 7

/-- The agenda opens with an organisation balance of 100. -/
def s0 : State := init (fun _ => 0) 100
/-- Holder 1 votes for (revision 1). -/
def s1 : State := castEffect p s0 1 .yes 1
/-- Holder 2 votes against (revision 1). -/
def s2 : State := castEffect p s1 2 .no 1
/-- Holder 2 revises its ballot to for (revision 2). -/
def s3 : State := castEffect p s2 2 .yes 2
/-- Holder 1 replaces its key. -/
def s4 : State := rebindEffect s3 1 9
/-- Time reaches the end of the vote. -/
def s5 : State := { s4 with now := 10 }
/-- Anyone closes the agenda. -/
def s6 : State := closeEffect p s5

theorem reach0 : Reachable p s0 := Reachable.init _ _

theorem reach1 : Reachable p s1 :=
  Reachable.step reach0 (Step.cast s0 1 .yes 1 0 ⟨rfl, by decide, by decide, rfl, by decide⟩)

theorem reach2 : Reachable p s2 :=
  Reachable.step reach1 (Step.cast s1 2 .no 1 0 ⟨rfl, by decide, by decide, rfl, by decide⟩)

theorem reach3 : Reachable p s3 :=
  Reachable.step reach2 (Step.cast s2 2 .yes 2 0 ⟨rfl, by decide, by decide, rfl, by decide⟩)

theorem reach4 : Reachable p s4 := Reachable.step reach3 (Step.rebind s3 1 9)

theorem reach5 : Reachable p s5 := Reachable.step reach4 (Step.tick s4 10 (by decide))

/-- The close is enabled: the stored tally equals the recomputed one and the balance of 100
    covers the payment of 7. -/
theorem close5 : CloseEnabled p s5 :=
  ⟨rfl, by decide, by intro c; cases c <;> decide, fun _ => by decide⟩

theorem reach6 : Reachable p s6 := Reachable.step reach5 (Step.close s5 close5)

/-- **Witness for Theorems 1–3 and Proposition 1.** A reachable state exists, after a revised
    ballot and a key replacement, in which the agenda is closed, the action was executed, the
    fixed amount was paid and the balance fell from 100 to 93; the tally is 80 for, 0 against,
    0 abstaining out of Ω = 100. -/
theorem witness_passing_close :
    ∃ s, Reachable p s ∧ s.status = .closed ∧ s.executed = true ∧ s.paid = p.amount ∧
      s.balance = 93 ∧ s.stored .yes = 80 ∧ s.stored .no = 0 ∧ s.stored .abstain = 0 ∧
      Omega p = 100 :=
  ⟨s6, reach6, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- A second run of the same agenda: holder 1 votes against (revision 1). -/
def t1 : State := castEffect p s0 1 .no 1
/-- Holder 2 votes for (revision 1). -/
def t2 : State := castEffect p t1 2 .yes 1
/-- Time reaches the end of the vote. -/
def t3 : State := { t2 with now := 10 }
/-- Anyone closes the agenda. -/
def t4 : State := closeEffect p t3

theorem reachT3 : Reachable p t3 :=
  Reachable.step
    (Reachable.step
      (Reachable.step reach0
        (Step.cast s0 1 .no 1 0 ⟨rfl, by decide, by decide, rfl, by decide⟩))
      (Step.cast t1 2 .yes 1 0 ⟨rfl, by decide, by decide, rfl, by decide⟩))
    (Step.tick t2 10 (by decide))

theorem closeT3 : CloseEnabled p t3 :=
  ⟨rfl, by decide, by intro c; cases c <;> decide, fun h => by revert h; decide⟩

theorem reachT4 : Reachable p t4 := Reachable.step reachT3 (Step.close t3 closeT3)

/-- **Witness for the defeated branch of Theorem 3.** A reachable closed state exists in which
    the rule failed (30 for, 50 against), nothing was executed, nothing was paid and the balance
    is unchanged. -/
theorem witness_defeated_close :
    ∃ s, Reachable p s ∧ s.status = .closed ∧ s.executed = false ∧ s.paid = 0 ∧
      s.balance = 100 ∧ s.stored .yes = 30 ∧ s.stored .no = 50 :=
  ⟨t4, reachT4, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- A third run with an organisation balance of 3, less than the payment of 7. -/
def u0 : State := init (fun _ => 0) 3
/-- Holder 1 votes for (revision 1). -/
def u1 : State := castEffect p u0 1 .yes 1
/-- Time reaches the end of the vote. The resolution passes, 50 to 0. -/
def u2 : State := { u1 with now := 10 }
/-- A deposit of 4 brings the balance to 7. -/
def u3 : State := { u2 with balance := u2.balance + 4 }
/-- Anyone closes the agenda. -/
def u4 : State := closeEffect p u3

theorem reachU2 : Reachable p u2 :=
  Reachable.step
    (Reachable.step (Reachable.init _ _)
      (Step.cast u0 1 .yes 1 0 ⟨rfl, by decide, by decide, rfl, by decide⟩))
    (Step.tick u1 10 (by decide))

theorem reachU3 : Reachable p u3 := Reachable.step reachU2 (Step.deposit u2 4)

theorem closeU3 : CloseEnabled p u3 :=
  ⟨rfl, by decide, by intro c; cases c <;> decide, fun _ => by decide⟩

theorem reachU4 : Reachable p u4 := Reachable.step reachU3 (Step.close u3 closeU3)

/-- **Witness for the balance condition of Theorem 3.** A reachable open state exists, at the end
    time and with a passing resolution, in which the close is not enabled because the balance
    does not cover the payment; after a deposit the close is enabled and pays exactly the fixed
    amount, leaving a balance of 0. -/
theorem witness_close_waits_for_funds :
    (Reachable p u2 ∧ u2.status = .opened ∧ p.tEnd ≤ u2.now ∧ passes p u2 = true ∧
      ¬ CloseEnabled p u2) ∧
    (Reachable p u4 ∧ u4.status = .closed ∧ u4.executed = true ∧ u4.paid = p.amount ∧
      u4.balance = 0) := by
  refine ⟨⟨reachU2, by decide, by decide, by decide, ?_⟩,
    ⟨reachU4, by decide, by decide, by decide, by decide⟩⟩
  intro h
  have hle : p.amount ≤ u2.balance := h.2.2.2 (by decide)
  revert hle
  decide

/-! ## 2. A certificate that the reader accepts -/

namespace Certificate

open MetaMUI.Voting.Certificate

/-- The reader's configuration: chain 1, genesis 2. -/
def cfg : Config := { chain := 1, genesis := 2 }

/-- A header of chain 1 with state root 77. -/
def hdr : Header := { chain := 1, root := 77 }

def aRow : AgendaRow := { closed := true, content := 5, snapshot := 6 }

/-- The tally of `witness_passing_close`, bound to chain 1, genesis 2 and agenda key 42. -/
def tRow : TallyRow :=
  { omega := 100, yes := 80, no := 0, abstain := 0, cast := 80, commitment := 45 }

/-- The state under root 77 holds the two rows under agenda key 42 and nothing else. -/
def agendaAt (r k : Nat) : Option AgendaRow := if r = 77 ∧ k = 42 then some aRow else none
def tallyAt (r k : Nat) : Option TallyRow := if r = 77 ∧ k = 42 then some tRow else none

/-- An inclusion proof is accepted exactly when the row is in the state (a sound proof system). -/
def provesA (r k : Nat) (v : AgendaRow) (_ : Unit) : Bool := decide (agendaAt r k = some v)
def provesT (r k : Nat) (v : TallyRow) (_ : Unit) : Bool := decide (tallyAt r k = some v)

/-- Only the header with root 77 on the reader's chain carries a quorum signature. -/
def quorumSigned (c : Config) (h : Header) : Bool := h.chain == c.chain && h.root == 77
def Finalized (h : Header) : Prop := h.root = 77

def commit (chain genesis key : Nat) : Nat := chain + genesis + key

def cert : Cert Unit :=
  { chain := 1, genesis := 2, header := hdr, key := 42, agenda := aRow, tally := tRow,
    proofA := (), proofT := () }

/-- **Witness for Theorem 4 and Corollary 2.** The three soundness hypotheses hold for this
    instance and the reader accepts the certificate, so the hypotheses of the certificate
    results can hold together. -/
theorem witness_certificate_accepted :
    (∀ c h, quorumSigned c h = true → Finalized h) ∧
    (∀ r k v π, provesA r k v π = true → agendaAt r k = some v) ∧
    (∀ r k v π, provesT r k v π = true → tallyAt r k = some v) ∧
    verify quorumSigned provesA provesT commit cfg cert = true := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro c h hq
    simp only [quorumSigned, Bool.and_eq_true, beq_iff_eq] at hq
    exact hq.2
  · intro r k v π h
    simpa [provesA] using h
  · intro r k v π h
    simpa [provesT] using h

end Certificate

end MetaMUI.Voting.Witness
