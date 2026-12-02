/-
  MetaMUI Voting — the model (Lean 4.22.0, core library only, no Mathlib).

  What is modelled
  * Named, weighted voting on a record-date roll with revision-based re-voting,
    permissionless close guarded by recomputation, and bound execution on a keyless account.

  What is assumed, not proved
  * Signature unforgeability appears only as the guard `s.key d = k` of `CastEnabled`:
    a ballot is accepted when it is signed under the key held for the DID.

  This file holds definitions only. The statements of the paper's results are in
  `Statements/Claims.lean` and their proofs in `Proofs/`.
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

/-- The resolution rule applied to the stored tally. -/
def passes (p : Params) (s : State) : Bool :=
  p.rule (Omega p) (s.stored .yes) (s.stored .no) (s.stored .abstain)

/-- An accepted ballot: the holder's previous contribution leaves the stored tally and the new
    one enters it. -/
def castEffect (p : Params) (s : State) (d : DID) (c : Choice) (r : Nat) : State :=
  { s with
    ballot := upd s.ballot d (some c)
    rev := fun e => if e = d then r else s.rev e
    stored := fun c' =>
      s.stored c' - contrib (p.w d) (s.ballot d) c' + contrib (p.w d) (some c) c' }

/-- A key replacement writes the key map and nothing else. -/
def rebindEffect (s : State) (d : DID) (k : Key) : State :=
  { s with key := fun e => if e = d then k else s.key e }

/-- The bound action: the flag is set and the fixed amount leaves the organisation's balance. -/
def execState (p : Params) (s : State) : State :=
  { s with status := .closed, executed := true, paid := p.amount, balance := s.balance - p.amount }

/-- The close: the action is executed when the rule holds, and only the status changes otherwise. -/
def closeEffect (p : Params) (s : State) : State :=
  if passes p s then execState p s else { s with status := .closed }

/-- Guard of the cast transition. `k` is the key under which the ballot is signed. -/
def CastEnabled (p : Params) (s : State) (d : DID) (r : Nat) (k : Key) : Prop :=
  s.status = .opened ∧ s.now < p.tEnd ∧ d ∈ p.roll ∧ s.key d = k ∧ s.rev d < r

/-- Guard of the close transition. It has no signer: anyone may close at or after `tEnd`.
    The stored tally must equal the recomputed one, and when the rule holds the organisation's
    balance must cover the payment, so that the close and the payment happen together or not
    at all. -/
def CloseEnabled (p : Params) (s : State) : Prop :=
  s.status = .opened ∧ p.tEnd ≤ s.now ∧
  (∀ c, s.stored c = tallyOf p.w s.ballot c p.roll) ∧
  (passes p s = true → p.amount ≤ s.balance)

/-- Ledger transitions. -/
inductive Step (p : Params) : State → State → Prop where
  | cast (s : State) (d : DID) (c : Choice) (r : Nat) (k : Key) (h : CastEnabled p s d r k) :
      Step p s (castEffect p s d c r)
  | rebind (s : State) (d : DID) (k : Key) :
      Step p s (rebindEffect s d k)
  | tick (s : State) (t : Nat) (h : s.now ≤ t) :
      Step p s { s with now := t }
  | deposit (s : State) (n : Nat) :
      Step p s { s with balance := s.balance + n }
  | close (s : State) (h : CloseEnabled p s) :
      Step p s (closeEffect p s)

def init (key : DID → Key) (balance : Nat) : State :=
  { status := .opened, ballot := fun _ => none, rev := fun _ => 0, stored := fun _ => 0,
    key := key, now := 0, balance := balance, paid := 0, executed := false }

inductive Reachable (p : Params) : State → Prop where
  | init (key : DID → Key) (balance : Nat) : Reachable p (init key balance)
  | step {s s' : State} : Reachable p s → Step p s s' → Reachable p s'

end MetaMUI.Voting
