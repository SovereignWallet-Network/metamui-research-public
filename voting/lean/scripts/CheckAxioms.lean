import Proofs
import Examples
open MetaMUI.Voting

-- Expected axioms throughout: none, `propext`, or `propext` and `Quot.sound`.

-- The results of the paper, with exactly the statements of `Statements/Claims.lean`.
#print axioms theorem1
#print axioms corollary1
#print axioms theorem2
#print axioms proposition1
#print axioms theorem3
#print axioms Certificate.theorem4
#print axioms Certificate.corollary2

-- Their parts, as the paper's proof sketches name them.
#print axioms inv_step
#print axioms inv_reachable
#print axioms thm1_eligibility
#print axioms cor1_rebind
#print axioms thm2_recompute
#print axioms prop1_override
#print axioms stale_revision_refused
#print axioms thm3_close
#print axioms thm3_safety
#print axioms thm3_no_alternative
#print axioms closed_immutable
#print axioms thm3_no_omission
#print axioms thm3_fundable
#print axioms thm3_atomic
#print axioms Certificate.thm4_soundness
#print axioms Certificate.cor2_unique
#print axioms Certificate.other_chain_refused

-- Concrete instances showing that the hypotheses can hold together.
#print axioms Witness.witness_passing_close
#print axioms Witness.witness_defeated_close
#print axioms Witness.witness_close_waits_for_funds
#print axioms Witness.Certificate.witness_certificate_accepted

-- For each result, its hypotheses hold together on those instances.
#print axioms Witness.hyp_theorem1
#print axioms Witness.hyp_corollary1
#print axioms Witness.hyp_theorem2
#print axioms Witness.hyp_proposition1
#print axioms Witness.hyp_theorem3
#print axioms Witness.hyp_theorem4
#print axioms Witness.hyp_corollary2
