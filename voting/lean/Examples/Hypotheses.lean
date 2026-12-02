/-
  MetaMUI Voting — the hypotheses of each result can hold (Lean 4.22.0, core library only).

  For each statement in `Statements/Claims.lean`, the theorem below proves that the hypotheses
  of that statement are satisfied together by the concrete instances of `Examples/Witness.lean`.
  The form of each proposition is the one that the Proof Atlas audit derives from the statement:
  every leading quantifier becomes an existential and every hypothesis a conjunct.
-/
import Examples.Witness

namespace MetaMUI.Voting.Witness

open MetaMUI.Voting

theorem hyp_theorem1 :
    ∃ (p : Params) (s : State) (d : DID) (c : Choice), Reachable p s ∧ s.ballot d = some c :=
  ⟨p, s6, 1, .yes, reach6, by decide⟩

theorem hyp_corollary1 : ∃ (_ : State) (_ : DID) (_ : Key), True :=
  ⟨s3, 1, 9, trivial⟩

theorem hyp_theorem2 : ∃ (p : Params) (s : State) (_ : Choice), Reachable p s :=
  ⟨p, s6, .yes, reach6⟩

/-- The second part is a stale revision: holder 2 is at revision 2 in `s3`, and 1 ≤ 2. -/
theorem hyp_proposition1 :
    (∃ (_ : Params) (_ : State) (_ : DID) (_ : Choice) (_ : Nat), True) ∧
    ∃ (_ : Params) (s : State) (d : DID) (r : Nat) (_ : Key), r ≤ s.rev d :=
  ⟨⟨p, s3, 2, .yes, 2, trivial⟩, ⟨p, s3, 2, 1, 0, by decide⟩⟩

/-- An enabled close of a passing vote, one of a defeated vote, an executed state, a step that
    changes the execution flag, a step from a closed state, and an open state at the end time
    whose balance covers the payment. -/
theorem hyp_theorem3 :
    (∃ (p : Params) (s : State), Reachable p s ∧ CloseEnabled p s ∧ passes p s = true) ∧
    (∃ (p : Params) (s : State), Reachable p s ∧ CloseEnabled p s ∧ passes p s = false) ∧
    (∃ (p : Params) (s : State), Reachable p s ∧ s.executed = true) ∧
    (∃ (p : Params) (s s' : State),
      Step p s s' ∧ (s'.executed ≠ s.executed ∨ s'.paid ≠ s.paid)) ∧
    (∃ (p : Params) (s s' : State), Step p s s' ∧ s.status = Status.closed) ∧
    ∃ (p : Params) (s : State),
      Reachable p s ∧ s.status = Status.opened ∧ p.tEnd ≤ s.now ∧
        (passes p s = true → p.amount ≤ s.balance) :=
  ⟨⟨p, s5, reach5, close5, by decide⟩,
   ⟨p, t3, reachT3, closeT3, by decide⟩,
   ⟨p, s6, reach6, by decide⟩,
   ⟨p, s5, s6, Step.close s5 close5, Or.inl (by decide)⟩,
   ⟨p, s6, { s6 with now := 11 }, Step.tick s6 11 (by decide), by decide⟩,
   ⟨p, s5, reach5, by decide, by decide, fun _ => by decide⟩⟩

open MetaMUI.Voting.Certificate in
theorem hyp_theorem4 :
    ∃ (Proof : Type) (Finalized : Header → Prop) (quorumSigned : Config → Header → Bool)
      (agendaAt : Nat → Nat → Option AgendaRow) (tallyAt : Nat → Nat → Option TallyRow)
      (provesA : Nat → Nat → AgendaRow → Proof → Bool)
      (provesT : Nat → Nat → TallyRow → Proof → Bool) (commit : Nat → Nat → Nat → Nat)
      (cfg : Config) (c : Cert Proof),
      (∀ cfg h, quorumSigned cfg h = true → Finalized h) ∧
      (∀ r k v π, provesA r k v π = true → agendaAt r k = some v) ∧
      (∀ r k v π, provesT r k v π = true → tallyAt r k = some v) ∧
      verify quorumSigned provesA provesT commit cfg c = true :=
  ⟨Unit, Witness.Certificate.Finalized, Witness.Certificate.quorumSigned,
    Witness.Certificate.agendaAt, Witness.Certificate.tallyAt, Witness.Certificate.provesA,
    Witness.Certificate.provesT, Witness.Certificate.commit, Witness.Certificate.cfg,
    Witness.Certificate.cert, Witness.Certificate.witness_certificate_accepted⟩

open MetaMUI.Voting.Certificate in
theorem hyp_corollary2 :
    ∃ (Proof : Type) (quorumSigned : Config → Header → Bool)
      (agendaAt : Nat → Nat → Option AgendaRow) (tallyAt : Nat → Nat → Option TallyRow)
      (provesA : Nat → Nat → AgendaRow → Proof → Bool)
      (provesT : Nat → Nat → TallyRow → Proof → Bool) (commit : Nat → Nat → Nat → Nat)
      (cfg : Config) (c₁ c₂ : Cert Proof),
      (∀ r k v π, provesA r k v π = true → agendaAt r k = some v) ∧
      (∀ r k v π, provesT r k v π = true → tallyAt r k = some v) ∧
      verify quorumSigned provesA provesT commit cfg c₁ = true ∧
      verify quorumSigned provesA provesT commit cfg c₂ = true ∧
      c₁.header = c₂.header ∧ c₁.key = c₂.key :=
  have h := Witness.Certificate.witness_certificate_accepted
  ⟨Unit, Witness.Certificate.quorumSigned, Witness.Certificate.agendaAt,
    Witness.Certificate.tallyAt, Witness.Certificate.provesA, Witness.Certificate.provesT,
    Witness.Certificate.commit, Witness.Certificate.cfg, Witness.Certificate.cert,
    Witness.Certificate.cert, h.2.1, h.2.2.1, h.2.2.2, h.2.2.2, rfl, rfl⟩

end MetaMUI.Voting.Witness
