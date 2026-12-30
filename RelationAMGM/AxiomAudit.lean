import RelationAMGM.Release
import RelationAMGM.Hypotheses
import RelationAMGM.Controls

/-! Axioms of the six released theorems, then of the theorems of the other files. -/
#print axioms RelationAMGM.Release.size_step
#print axioms RelationAMGM.Release.relation_step
#print axioms RelationAMGM.Release.log_bound
#print axioms RelationAMGM.Release.certified_bound
#print axioms RelationAMGM.Release.share_bound
#print axioms RelationAMGM.Release.sharp_example

/-! `Controls.lean` -/
#print axioms RelationAMGMControls.logC_three
#print axioms RelationAMGMControls.const_one
#print axioms RelationAMGMControls.const_third
#print axioms RelationAMGMControls.three_lt
#print axioms RelationAMGMControls.alpha_one
#print axioms RelationAMGMControls.halpha_needed
#print axioms RelationAMGMControls.alpha_two
#print axioms RelationAMGMControls.hsum_needed
#print axioms RelationAMGMControls.alpha_three
#print axioms RelationAMGMControls.hrel_direction_needed
#print axioms RelationAMGMControls.alpha_no_relation
#print axioms RelationAMGMControls.const_sqrt_two
#print axioms RelationAMGMControls.hcw_needed
#print axioms RelationAMGMControls.satisfiable
#print axioms RelationAMGMControls.satisfiable_active

/-! `Hypotheses.lean` -/
#print axioms RelationAMGMHypotheses.relation_step_weaker
#print axioms RelationAMGMHypotheses.log_bound_weaker
#print axioms RelationAMGMHypotheses.certified_bound_weaker
#print axioms RelationAMGMHypotheses.certified_bound_nonneg
#print axioms RelationAMGMHypotheses.share_bound_weaker
#print axioms RelationAMGMHypotheses.share_bound_nonneg
#print axioms RelationAMGMHypotheses.needs_hc
#print axioms RelationAMGMHypotheses.needs_hw
#print axioms RelationAMGMHypotheses.needs_hw1
#print axioms RelationAMGMHypotheses.needs_hH
#print axioms RelationAMGMHypotheses.needs_hlam
#print axioms RelationAMGMHypotheses.needs_htheta
#print axioms RelationAMGMHypotheses.needs_htheta1
#print axioms RelationAMGMHypotheses.needs_hm
#print axioms RelationAMGMHypotheses.needs_hmx
#print axioms RelationAMGMHypotheses.size_step_needs_hx
#print axioms RelationAMGMHypotheses.relation_step_needs_hx
#print axioms RelationAMGMHypotheses.log_bound_needs_hx

/-! `Proof.lean` -/
#print axioms RelationAMGM.Proof.exists_pos_weight
#print axioms RelationAMGM.Proof.amgm_log
#print axioms RelationAMGM.Proof.mono_pos
#print axioms RelationAMGM.Proof.log_mono
#print axioms RelationAMGM.Proof.size_ineq
#print axioms RelationAMGM.Proof.relation_ineq
#print axioms RelationAMGM.Proof.sum_alpha_mul
#print axioms RelationAMGM.Proof.log_ineq
#print axioms RelationAMGM.Proof.certified_ineq
#print axioms RelationAMGM.Proof.share_ineq
#print axioms RelationAMGM.Proof.sharp_value
