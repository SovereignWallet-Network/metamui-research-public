/-
  MetaMUI Voting — the statements of the paper's results (Lean 4.22.0, core library only).

  Each result of the paper that has a Lean counterpart is one `Prop` below. Titles and numbers
  follow the paper (v2.4). The proofs are in `Proofs/` and cannot change what is stated here:
  this file imports definitions only.
-/
import Statements.Model
import Statements.Certificate

namespace MetaMUI.Voting.Claims

open MetaMUI.Voting

/-- **Theorem 1 (eligibility and uniqueness of effective named ballots).** In every reachable
    state each effective ballot belongs to a holder on the record-date roll, and the three
    totals together never exceed the eligible weight Ω. A holder has one effective ballot by
    construction: the ballots are a function of the DID. -/
def Theorem1 : Prop :=
  ∀ (p : Params) (s : State), Reachable p s →
    (∀ d c, s.ballot d = some c → d ∈ p.roll) ∧
    s.stored .yes + s.stored .no + s.stored .abstain ≤ Omega p

/-- **Corollary 1 (keys and weight are separate).** Replacing a key changes no ballot, tally,
    status or execution flag. The weights are parameters of the agenda and no transition
    writes them. -/
def Corollary1 : Prop :=
  ∀ (s : State) (d : DID) (k : Key),
    (rebindEffect s d k).ballot = s.ballot ∧ (rebindEffect s d k).stored = s.stored ∧
    (rebindEffect s d k).status = s.status ∧ (rebindEffect s d k).executed = s.executed

/-- **Theorem 2 (recomputation in named voting).** In every reachable state the stored tally
    equals the tally recomputed from the effective ballots. -/
def Theorem2 : Prop :=
  ∀ (p : Params) (s : State), Reachable p s →
    ∀ c, s.stored c = tallyOf p.w s.ballot c p.roll

/-- **Proposition 1 (correction after unauthorised use of a key).** After an accepted ballot the
    holder's effective choice is the new one, whatever was recorded before; and a ballot whose
    revision does not exceed the recorded one is not accepted. -/
def Proposition1 : Prop :=
  (∀ (p : Params) (s : State) (d : DID) (c : Choice) (r : Nat),
    (castEffect p s d c r).ballot d = some c) ∧
  (∀ (p : Params) (s : State) (d : DID) (r : Nat) (k : Key),
    r ≤ s.rev d → ¬ CastEnabled p s d r k)

/-- **Theorem 3 (atomic execution in the model).**
    (a) An enabled close in a reachable state closes the agenda and executes the action exactly
        when the rule holds; if it holds, the fixed amount is recorded as paid and the balance
        falls by exactly that amount; if it does not, nothing is paid and the balance is unchanged.
    (b) In a reachable state an executed action implies a closed agenda, a satisfied rule and
        the fixed amount paid.
    (c) Only an enabled close can change the execution flag or the amount paid.
    (d) After the close no transition changes the ballots, the tally, the status, the flag or
        the amount paid, so the action cannot be executed again.
    (e) In a reachable open state at or after the end time the close is enabled whenever the
        balance covers the payment of a passing resolution, and some deposit always makes it so. -/
def Theorem3 : Prop :=
  (∀ (p : Params) (s : State), Reachable p s → CloseEnabled p s →
    (closeEffect p s).status = .closed ∧ (closeEffect p s).executed = passes p s ∧
    (passes p s = true →
      (closeEffect p s).paid = p.amount ∧ (closeEffect p s).balance + p.amount = s.balance) ∧
    (passes p s = false →
      (closeEffect p s).paid = 0 ∧ (closeEffect p s).balance = s.balance)) ∧
  (∀ (p : Params) (s : State), Reachable p s → s.executed = true →
    s.status = .closed ∧ passes p s = true ∧ s.paid = p.amount) ∧
  (∀ (p : Params) (s s' : State), Step p s s' →
    (s'.executed ≠ s.executed ∨ s'.paid ≠ s.paid) →
    CloseEnabled p s ∧ s' = closeEffect p s) ∧
  (∀ (p : Params) (s s' : State), Step p s s' → s.status = .closed →
    s'.ballot = s.ballot ∧ s'.stored = s.stored ∧ s'.status = .closed ∧
    s'.executed = s.executed ∧ s'.paid = s.paid) ∧
  (∀ (p : Params) (s : State), Reachable p s → s.status = .opened → p.tEnd ≤ s.now →
    ((passes p s = true → p.amount ≤ s.balance) → CloseEnabled p s) ∧
    (∃ n, CloseEnabled p { s with balance := s.balance + n }))

open Certificate in
/-- **Theorem 4 (soundness of the summary certificate).** Assume that a quorum signature implies
    finality and that an inclusion proof binds a row to a state root. If the reader accepts a
    certificate, then a state of the reader's own chain was finalised that holds this agenda as
    closed with exactly this tally; the tally is bound to the reader's chain instance and is
    internally consistent. -/
def Theorem4 : Prop :=
  ∀ (Proof : Type) (Finalized : Header → Prop) (quorumSigned : Config → Header → Bool)
    (agendaAt : Nat → Nat → Option AgendaRow) (tallyAt : Nat → Nat → Option TallyRow)
    (provesA : Nat → Nat → AgendaRow → Proof → Bool)
    (provesT : Nat → Nat → TallyRow → Proof → Bool) (commit : Nat → Nat → Nat → Nat),
    (∀ cfg h, quorumSigned cfg h = true → Finalized h) →
    (∀ r k v π, provesA r k v π = true → agendaAt r k = some v) →
    (∀ r k v π, provesT r k v π = true → tallyAt r k = some v) →
    ∀ (cfg : Config) (c : Cert Proof),
      verify quorumSigned provesA provesT commit cfg c = true →
      Finalized c.header ∧ c.header.chain = cfg.chain ∧
      agendaAt c.header.root c.key = some c.agenda ∧ c.agenda.closed = true ∧
      tallyAt c.header.root c.key = some c.tally ∧
      c.tally.commitment = commit cfg.chain cfg.genesis c.key ∧
      c.tally.yes + c.tally.no + c.tally.abstain = c.tally.cast ∧
      c.tally.cast ≤ c.tally.omega

open Certificate in
/-- **Corollary 2 (agreement at one commitment).** Two certificates accepted against the same
    signed commitment and agenda key carry the same agenda row and the same tally row, whoever
    presented them. -/
def Corollary2 : Prop :=
  ∀ (Proof : Type) (quorumSigned : Config → Header → Bool)
    (agendaAt : Nat → Nat → Option AgendaRow) (tallyAt : Nat → Nat → Option TallyRow)
    (provesA : Nat → Nat → AgendaRow → Proof → Bool)
    (provesT : Nat → Nat → TallyRow → Proof → Bool) (commit : Nat → Nat → Nat → Nat),
    (∀ r k v π, provesA r k v π = true → agendaAt r k = some v) →
    (∀ r k v π, provesT r k v π = true → tallyAt r k = some v) →
    ∀ (cfg : Config) (c₁ c₂ : Cert Proof),
      verify quorumSigned provesA provesT commit cfg c₁ = true →
      verify quorumSigned provesA provesT commit cfg c₂ = true →
      c₁.header = c₂.header → c₁.key = c₂.key →
      c₁.agenda = c₂.agenda ∧ c₁.tally = c₂.tally

end MetaMUI.Voting.Claims
