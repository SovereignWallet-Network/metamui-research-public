/-
  MetaMUI Voting — proofs of Theorem 4 and Corollary 2 (Lean 4.22.0, core library only).

  The statements proved here are fixed in `Statements/Claims.lean`. The theorems named
  `theorem4` and `corollary2` have exactly those statements as their types.
-/
import Statements.Claims

namespace MetaMUI.Voting.Certificate

variable {Proof : Type}
variable (Finalized : Header → Prop)
variable (quorumSigned : Config → Header → Bool)
variable (agendaAt : Nat → Nat → Option AgendaRow)
variable (tallyAt : Nat → Nat → Option TallyRow)
variable (provesA : Nat → Nat → AgendaRow → Proof → Bool)
variable (provesT : Nat → Nat → TallyRow → Proof → Bool)
variable (commit : Nat → Nat → Nat → Nat)

theorem thm4_soundness
    (sig_sound : ∀ cfg h, quorumSigned cfg h = true → Finalized h)
    (proofA_sound : ∀ r k v π, provesA r k v π = true → agendaAt r k = some v)
    (proofT_sound : ∀ r k v π, provesT r k v π = true → tallyAt r k = some v)
    (cfg : Config) (c : Cert Proof)
    (h : verify quorumSigned provesA provesT commit cfg c = true) :
    Finalized c.header ∧ c.header.chain = cfg.chain ∧
    agendaAt c.header.root c.key = some c.agenda ∧ c.agenda.closed = true ∧
    tallyAt c.header.root c.key = some c.tally ∧
    c.tally.commitment = commit cfg.chain cfg.genesis c.key ∧
    c.tally.yes + c.tally.no + c.tally.abstain = c.tally.cast ∧
    c.tally.cast ≤ c.tally.omega := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hchain⟩, hsig⟩, hA⟩, hT⟩, hclosed⟩, hcommit⟩, hsum⟩, hle⟩ := h
  exact ⟨sig_sound cfg c.header hsig, hchain, proofA_sound _ _ _ _ hA, hclosed,
    proofT_sound _ _ _ _ hT, hcommit, hsum, hle⟩

theorem cor2_unique
    (proofA_sound : ∀ r k v π, provesA r k v π = true → agendaAt r k = some v)
    (proofT_sound : ∀ r k v π, provesT r k v π = true → tallyAt r k = some v)
    (cfg : Config) (c₁ c₂ : Cert Proof)
    (h₁ : verify quorumSigned provesA provesT commit cfg c₁ = true)
    (h₂ : verify quorumSigned provesA provesT commit cfg c₂ = true)
    (hh : c₁.header = c₂.header) (hk : c₁.key = c₂.key) :
    c₁.agenda = c₂.agenda ∧ c₁.tally = c₂.tally := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h₁ h₂
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hA₁⟩, hT₁⟩, _⟩, _⟩, _⟩, _⟩ := h₁
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hA₂⟩, hT₂⟩, _⟩, _⟩, _⟩, _⟩ := h₂
  have a₁ := proofA_sound _ _ _ _ hA₁
  have a₂ := proofA_sound _ _ _ _ hA₂
  have t₁ := proofT_sound _ _ _ _ hT₁
  have t₂ := proofT_sound _ _ _ _ hT₂
  rw [hh, hk] at a₁ t₁
  exact ⟨Option.some.inj (a₁.symm.trans a₂), Option.some.inj (t₁.symm.trans t₂)⟩

/-- The header's own chain id must be compared: a certificate whose signed header names another
    chain is refused, even if its unsigned label claims the reader's chain. -/
theorem other_chain_refused (cfg : Config) (c : Cert Proof) (hne : c.header.chain ≠ cfg.chain) :
    verify quorumSigned provesA provesT commit cfg c = false := by
  have hb : (c.header.chain == cfg.chain) = false := by simpa using hne
  simp [verify, hb]

/-! ## The results as stated in `Statements/Claims.lean` -/

theorem theorem4 : Claims.Theorem4 :=
  fun _ Finalized quorumSigned agendaAt tallyAt provesA provesT commit hs ha ht cfg c h =>
    thm4_soundness Finalized quorumSigned agendaAt tallyAt provesA provesT commit hs ha ht cfg c h

theorem corollary2 : Claims.Corollary2 :=
  fun _ quorumSigned agendaAt tallyAt provesA provesT commit ha ht cfg c₁ c₂ h₁ h₂ hh hk =>
    cor2_unique quorumSigned agendaAt tallyAt provesA provesT commit ha ht cfg c₁ c₂ h₁ h₂ hh hk

end MetaMUI.Voting.Certificate
