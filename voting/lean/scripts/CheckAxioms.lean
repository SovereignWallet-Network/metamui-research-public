import MetaMUIVoting
import MetaMUIVotingWitness
open MetaMUI.Voting

-- Every result that the paper cites. Expected axioms: none, `propext`, or `propext` and `Quot.sound`.
#print axioms inv_step
#print axioms inv_reachable
#print axioms thm1_eligibility
#print axioms cor1_rebind
#print axioms thm2_recompute
#print axioms prop1_override
#print axioms stale_revision_refused
#print axioms thm3_safety
#print axioms thm3_no_omission
#print axioms thm3_no_alternative
#print axioms closed_immutable
#print axioms thm3_atomic
#print axioms Certificate.thm4_soundness
#print axioms Certificate.cor2_unique
#print axioms Certificate.other_chain_refused

-- Concrete instances showing that the hypotheses can hold together.
#print axioms Witness.witness_passing_close
#print axioms Witness.witness_defeated_close
#print axioms Witness.Certificate.witness_certificate_accepted
#print axioms Witness.Certificate.witness_certificate_conclusion
