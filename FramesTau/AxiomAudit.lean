/-
FramesTau.AxiomAudit: the axioms of the released bound on tau and of the two statement sanity checks. Required (as in
Frames36): exactly [propext, Classical.choice, Quot.sound]; no sorryAx, no ofReduceBool, no trustCompiler. The last line
is the audit's built-in check: the PINNED name still carries Statement.lean's own sorry and must show sorryAx.
-/
import FramesTau.Release
import FramesTau.StatementChecks2

#print axioms FramesTau.Release.tau_bound
#print axioms FramesTau.qf_eq
#print axioms FramesTau.tau_star_spec
#print axioms FramesTau.tau_bound
