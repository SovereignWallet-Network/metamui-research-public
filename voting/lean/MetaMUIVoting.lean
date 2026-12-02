/-
  MetaMUI Voting — machine-checked model (Lean 4.22.0, core library only, no Mathlib).

  What is modelled
  * Named, weighted voting on a record-date roll with revision-based re-voting,
    permissionless close guarded by recomputation, and bound execution on a keyless account.
  * The off-ledger summary certificate verifier.

  What is assumed, not proved
  * Signature unforgeability and the ledger's finality rule appear only as guards and
    hypotheses (`hkey`, `sig_sound`, `proofA_sound`, `proofT_sound`).
  This is a model of the protocol, not of the Rust implementation.
-/

namespace MetaMUI.Voting

abbrev DID := Nat
abbrev Key := Nat

inductive Choice where
  | yes | no | abstain
  deriving DecidableEq, Repr

/-! ## 1. Tally arithmetic over a roll -/

/-- Contribution of one holder of weight `w` with effective ballot `b` to choice `c`. -/
def contrib (w : Nat) (b : Option Choice) (c : Choice) : Nat :=
  if b = some c then w else 0

/-- The tally of choice `c` recomputed from the effective ballots over the roll. -/
def tallyOf (w : DID → Nat) (b : DID → Option Choice) (c : Choice) : List DID → Nat
  | [] => 0
  | d :: ds => contrib (w d) (b d) c + tallyOf w b c ds

/-- Total eligible weight Ω. -/
def total (w : DID → Nat) : List DID → Nat
  | [] => 0
  | d :: ds => w d + total w ds

/-- Replace the effective ballot of `d`. -/
def upd (b : DID → Option Choice) (d : DID) (x : Option Choice) : DID → Option Choice :=
  fun e => if e = d then x else b e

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

/-! ## 2. The ledger state machine -/

inductive Status where
  | opened | closed
  deriving DecidableEq, Repr

/-- Fixed at agenda creation. `rule Ω Y N A` is the resolution rule; `amount` is the bound action. -/
structure Params where
  roll : List DID
  nodup : roll.Nodup
  w : DID → Nat
  tEnd : Nat
  rule : Nat → Nat → Nat → Nat → Bool
  amount : Nat

structure State where
  status : Status
  ballot : DID → Option Choice
  rev : DID → Nat
  stored : Choice → Nat
  key : DID → Key
  now : Nat
  balance : Nat
  paid : Nat
  executed : Bool

def Omega (p : Params) : Nat := total p.w p.roll

def passes (p : Params) (s : State) : Bool :=
  p.rule (Omega p) (s.stored .yes) (s.stored .no) (s.stored .abstain)

def castEffect (p : Params) (s : State) (d : DID) (c : Choice) (r : Nat) : State :=
  { s with
    ballot := upd s.ballot d (some c)
    rev := fun e => if e = d then r else s.rev e
    stored := fun c' =>
      s.stored c' - contrib (p.w d) (s.ballot d) c' + contrib (p.w d) (some c) c' }

def execState (p : Params) (s : State) : State :=
  { s with status := .closed, executed := true, paid := p.amount, balance := s.balance - p.amount }

def closeEffect (p : Params) (s : State) : State :=
  if passes p s then execState p s else { s with status := .closed }

/-- Ledger transitions. `close` has no signer: anyone may call it at or after `tEnd`. -/
inductive Step (p : Params) : State → State → Prop where
  | cast (s : State) (d : DID) (c : Choice) (r : Nat) (k : Key)
      (hopen : s.status = .opened) (htime : s.now < p.tEnd) (hroll : d ∈ p.roll)
      (hkey : s.key d = k) (hrev : s.rev d < r) :
      Step p s (castEffect p s d c r)
  | rebind (s : State) (d : DID) (k : Key) :
      Step p s { s with key := fun e => if e = d then k else s.key e }
  | tick (s : State) (t : Nat) (h : s.now ≤ t) :
      Step p s { s with now := t }
  | deposit (s : State) (n : Nat) :
      Step p s { s with balance := s.balance + n }
  | close (s : State) (hopen : s.status = .opened) (htime : p.tEnd ≤ s.now)
      (hrecompute : ∀ c, s.stored c = tallyOf p.w s.ballot c p.roll) :
      Step p s (closeEffect p s)

def init (key : DID → Key) (balance : Nat) : State :=
  { status := .opened, ballot := fun _ => none, rev := fun _ => 0, stored := fun _ => 0,
    key := key, now := 0, balance := balance, paid := 0, executed := false }

inductive Reachable (p : Params) : State → Prop where
  | init (key : DID → Key) (balance : Nat) : Reachable p (init key balance)
  | step {s s' : State} : Reachable p s → Step p s s' → Reachable p s'

/-- The invariant carried by every reachable state. -/
structure Inv (p : Params) (s : State) : Prop where
  recompute : ∀ c, s.stored c = tallyOf p.w s.ballot c p.roll
  eligible : ∀ d c, s.ballot d = some c → d ∈ p.roll
  exec_sound : s.executed = true → s.status = .closed ∧ passes p s = true ∧ s.paid = p.amount
  no_exec : s.executed = false → s.paid = 0
  closed_exec : s.status = .closed → s.executed = passes p s

theorem tallyOf_none (w : DID → Nat) (c : Choice) :
    ∀ l : List DID, tallyOf w (fun _ => none) c l = 0
  | [] => rfl
  | _ :: ds => by simp [tallyOf, contrib, tallyOf_none w c ds]

theorem inv_init (p : Params) (key : DID → Key) (balance : Nat) : Inv p (init key balance) where
  recompute := by intro c; simp [init, tallyOf_none]
  eligible := by intro d c h; simp [init] at h
  exec_sound := by intro h; simp [init] at h
  no_exec := by intro _; rfl
  closed_exec := by intro h; simp [init] at h

theorem inv_step (p : Params) {s s' : State} (hi : Inv p s) (hs : Step p s s') : Inv p s' := by
  cases hs with
  | cast d c r k hopen htime hroll hkey hrev =>
      have hstored : ∀ c', (castEffect p s d c r).stored c'
          = tallyOf p.w (upd s.ballot d (some c)) c' p.roll := by
        intro c'
        have h1 := tally_upd_in p.w s.ballot c' d (some c) p.roll p.nodup hroll
        have h2 := contrib_le_tally p.w s.ballot c' d p.roll hroll
        have h3 := hi.recompute c'
        simp [castEffect]
        omega
      have hexec : s.executed = false := by
        cases hx : s.executed with
        | false => rfl
        | true => have := (hi.exec_sound hx).1; rw [hopen] at this; cases this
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
  | close hopen htime hrec =>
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
        have hexec : s.executed = false := by
          cases hx : s.executed with
          | false => rfl
          | true => have := (hi.exec_sound hx).1; rw [hopen] at this; cases this
        rw [hce]
        refine ⟨hi.recompute, hi.eligible, ?_, ?_, ?_⟩
        · intro h; simp [hexec] at h
        · intro _; simpa using hi.no_exec hexec
        · intro _; simpa [passes, hexec] using hpf.symm

theorem inv_reachable (p : Params) {s : State} (h : Reachable p s) : Inv p s := by
  induction h with
  | init key balance => exact inv_init p key balance
  | step _ hs ih => exact inv_step p ih hs

/-! ## 3. Theorems of the paper. Titles, numbers and theorem names follow the paper (v2.3). -/

/-- **Theorem 1 (eligibility and uniqueness of effective named ballots).** Every effective ballot belongs to a holder on
    the record-date roll; a holder has one effective ballot (the state is a function of the DID);
    and the three totals together never exceed the eligible weight Ω. -/
theorem thm1_eligibility (p : Params) {s : State} (h : Reachable p s) :
    (∀ d c, s.ballot d = some c → d ∈ p.roll) ∧
    s.stored .yes + s.stored .no + s.stored .abstain ≤ Omega p := by
  have hi := inv_reachable p h
  refine ⟨hi.eligible, ?_⟩
  have := tally_sum_le_total p.w s.ballot p.roll
  rw [hi.recompute .yes, hi.recompute .no, hi.recompute .abstain]
  exact this

/-- **Corollary 1 (keys and weight are separate).** Rebinding a key changes neither
    the roll weights nor any ballot, tally or execution state. -/
theorem cor1_rebind (s : State) (d : DID) (k : Key) :
    let s' : State := { s with key := fun e => if e = d then k else s.key e }
    s'.ballot = s.ballot ∧ s'.stored = s.stored ∧ s'.status = s.status ∧
    s'.executed = s.executed := by
  simp

/-- **Theorem 2 (recomputation in named voting).** In every reachable state the
    incrementally maintained tally equals the tally recomputed from the ballots. -/
theorem thm2_recompute (p : Params) {s : State} (h : Reachable p s) (c : Choice) :
    s.stored c = tallyOf p.w s.ballot c p.roll :=
  (inv_reachable p h).recompute c

/-- **Proposition 1 (correction after unauthorised use of a key), revision step.** After an accepted cast the
    holder's effective ballot is the new choice, whatever was recorded before. -/
theorem prop1_override (p : Params) (s : State) (d : DID) (c : Choice) (r : Nat) :
    (castEffect p s d c r).ballot d = some c := by
  simp [castEffect, upd_same]

/-- A stale revision is not an enabled transition: `cast` requires a strictly higher revision. -/
theorem stale_revision_refused (p : Params) (s : State) (d : DID) (r : Nat) (k : Key)
    (hstale : r ≤ s.rev d) :
    ¬ (s.status = .opened ∧ s.now < p.tEnd ∧ d ∈ p.roll ∧ s.key d = k ∧ s.rev d < r) := by
  intro h; omega

/-- **Theorem 3 (atomic execution in the model), safety.** If the action was executed then the agenda is
    closed, the resolution rule holds on the stored (= recomputed) tally, and exactly the
    amount fixed at creation was paid. -/
theorem thm3_safety (p : Params) {s : State} (h : Reachable p s) (hx : s.executed = true) :
    s.status = .closed ∧ passes p s = true ∧ s.paid = p.amount ∧
    (∀ c, s.stored c = tallyOf p.w s.ballot c p.roll) := by
  have hi := inv_reachable p h
  obtain ⟨h1, h2, h3⟩ := hi.exec_sound hx
  exact ⟨h1, h2, h3, hi.recompute⟩

/-- **Theorem 3, no omission.** In every reachable open state at or after the end time the
    close transition is enabled with no signer, and it executes the action iff the rule holds. -/
theorem thm3_no_omission (p : Params) {s : State} (h : Reachable p s)
    (hopen : s.status = .opened) (htime : p.tEnd ≤ s.now) :
    ∃ s', Step p s s' ∧ s'.status = .closed ∧ s'.executed = passes p s := by
  have hi := inv_reachable p h
  refine ⟨closeEffect p s, Step.close s hopen htime hi.recompute, ?_, ?_⟩
  · unfold closeEffect; split <;> rfl
  · have hexec : s.executed = false := by
      cases hx : s.executed with
      | false => rfl
      | true => have := (hi.exec_sound hx).1; rw [hopen] at this; cases this
    unfold closeEffect
    split
    · rename_i hp; simp [hp, execState]
    · rename_i hp; simp [hexec]; simpa using hp

/-- **Theorem 3, no alternative path.** Only `close` can set `executed` or change `paid`;
    every other transition leaves both unchanged. -/
theorem thm3_no_alternative (p : Params) {s s' : State} (hs : Step p s s')
    (hne : s'.executed ≠ s.executed ∨ s'.paid ≠ s.paid) :
    s.status = .opened ∧ p.tEnd ≤ s.now ∧ s' = closeEffect p s := by
  cases hs with
  | cast d c r k hopen htime hroll hkey hrev => simp [castEffect] at hne
  | rebind d k => simp at hne
  | tick t h => simp at hne
  | deposit n => simp at hne
  | close hopen htime hrec => exact ⟨hopen, htime, rfl⟩

/-- After the close, ballots, tally, status, execution flag and payment are immutable. -/
theorem closed_immutable (p : Params) {s s' : State} (hs : Step p s s')
    (hc : s.status = .closed) :
    s'.ballot = s.ballot ∧ s'.stored = s.stored ∧ s'.status = .closed ∧
    s'.executed = s.executed ∧ s'.paid = s.paid := by
  cases hs with
  | cast d c r k hopen htime hroll hkey hrev => rw [hc] at hopen; cases hopen
  | rebind d k => exact ⟨rfl, rfl, hc, rfl, rfl⟩
  | tick t h => exact ⟨rfl, rfl, hc, rfl, rfl⟩
  | deposit n => exact ⟨rfl, rfl, hc, rfl, rfl⟩
  | close hopen htime hrec => rw [hc] at hopen; cases hopen

/-- **Theorem 3, atomicity.** The close transition either performs the whole action
    (flag, payment) or none of it. -/
theorem thm3_atomic (p : Params) (s : State) :
    ((closeEffect p s).executed = true ∧ (closeEffect p s).paid = p.amount) ∨
    ((closeEffect p s).executed = s.executed ∧ (closeEffect p s).paid = s.paid) := by
  unfold closeEffect
  split
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩

/-! ## 4. Theorem 4: the off-ledger summary certificate -/

namespace Certificate

structure Header where
  chain : Nat
  root : Nat
  deriving DecidableEq

structure Config where
  chain : Nat
  genesis : Nat

structure AgendaRow where
  closed : Bool
  content : Nat
  snapshot : Nat
  deriving DecidableEq

structure TallyRow where
  omega : Nat
  yes : Nat
  no : Nat
  abstain : Nat
  cast : Nat
  commitment : Nat
  deriving DecidableEq

structure Cert (Proof : Type) where
  chain : Nat
  genesis : Nat
  header : Header
  key : Nat
  agenda : AgendaRow
  tally : TallyRow
  proofA : Proof
  proofT : Proof

variable {Proof : Type}
variable (Finalized : Header → Prop)
variable (quorumSigned : Config → Header → Bool)
variable (agendaAt : Nat → Nat → Option AgendaRow)
variable (tallyAt : Nat → Nat → Option TallyRow)
variable (provesA : Nat → Nat → AgendaRow → Proof → Bool)
variable (provesT : Nat → Nat → TallyRow → Proof → Bool)
variable (commit : Nat → Nat → Nat → Nat)

/-- The reader's check. It reads the certificate and the reader's own configuration only. -/
def verify (cfg : Config) (c : Cert Proof) : Bool :=
  c.chain == cfg.chain && c.genesis == cfg.genesis
    && c.header.chain == cfg.chain
    && quorumSigned cfg c.header
    && provesA c.header.root c.key c.agenda c.proofA
    && provesT c.header.root c.key c.tally c.proofT
    && c.agenda.closed
    && c.tally.commitment == commit cfg.chain cfg.genesis c.key
    && c.tally.yes + c.tally.no + c.tally.abstain == c.tally.cast
    && decide (c.tally.cast ≤ c.tally.omega)

/-- **Theorem 4 (soundness of the summary certificate).**
    Assume a quorum signature implies finality (`sig_sound`) and an inclusion proof binds a row
    to a state root (`proof_sound`). If the reader accepts, then a block of the reader's own
    chain was finalized whose state holds this agenda as closed with exactly this tally, the
    tally is bound to the reader's chain instance, and the tally is internally consistent. -/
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

/-- **Corollary 2 (agreement at one commitment).** Two certificates accepted against the same
    finalized header and agenda key carry the same agenda row and the same tally, whoever
    presented them. -/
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

end Certificate

end MetaMUI.Voting
