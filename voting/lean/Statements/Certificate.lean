/-
  MetaMUI Voting — the off-ledger summary certificate and the reader's check
  (Lean 4.22.0, core library only).

  Signatures, the finality rule and inclusion proofs are abstract: `quorumSigned`, `provesA`
  and `provesT` are parameters of `verify`, and their soundness enters the certificate theorem
  as hypotheses. Definitions only.
-/

namespace MetaMUI.Voting.Certificate

/-- A signed commitment to a state of the voting chain. -/
structure Header where
  chain : Nat
  root : Nat
  deriving DecidableEq

/-- The reader's own configuration. -/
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

/-- A summary certificate: unsigned labels, the signed commitment, the agenda key, and the
    agenda and tally rows with their inclusion proofs. -/
structure Cert (Proof : Type) where
  chain : Nat
  genesis : Nat
  header : Header
  key : Nat
  agenda : AgendaRow
  tally : TallyRow
  proofA : Proof
  proofT : Proof

/-- The reader's check. It reads the certificate and the reader's own configuration only. -/
def verify {Proof : Type} (quorumSigned : Config → Header → Bool)
    (provesA : Nat → Nat → AgendaRow → Proof → Bool)
    (provesT : Nat → Nat → TallyRow → Proof → Bool)
    (commit : Nat → Nat → Nat → Nat) (cfg : Config) (c : Cert Proof) : Bool :=
  c.chain == cfg.chain && c.genesis == cfg.genesis
    && c.header.chain == cfg.chain
    && quorumSigned cfg c.header
    && provesA c.header.root c.key c.agenda c.proofA
    && provesT c.header.root c.key c.tally c.proofT
    && c.agenda.closed
    && c.tally.commitment == commit cfg.chain cfg.genesis c.key
    && c.tally.yes + c.tally.no + c.tally.abstain == c.tally.cast
    && decide (c.tally.cast ≤ c.tally.omega)

end MetaMUI.Voting.Certificate
