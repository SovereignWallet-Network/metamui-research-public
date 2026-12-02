/-
  MetaMUI Voting — contract for the Proof Atlas audit.

  The audit checks, for each result, that the named theorem has exactly the type of the named
  statement in `Statements/Claims.lean`. This file only brings the statements, the proofs and
  the examples into scope; it defines nothing.
-/
import Statements.Claims
import Proofs.Voting
import Proofs.Certificate
import Examples.Hypotheses
