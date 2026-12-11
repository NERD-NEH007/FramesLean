import FramesCeiling.Real.Statement
import FramesCeiling.Real.Embedding
import FramesCeiling.Ceiling

/-! Theorem B over the real numbers, in the pointwise, feasible-floor and supremum conventions. -/
namespace RealCeilingProof
open FramesCeiling

theorem real_ceiling : RealCeiling := real_of_complex CeilingProof.complex_ceiling

theorem real_floor_ceiling : FloorCeiling ℝ := (CeilingProof.floor_equivalence ℝ).mp real_ceiling

theorem real_sup_ceiling : SupCeiling ℝ :=
  CeilingProof.sup_bridge ℝ real_ceiling (CeilingProof.floors_nonempty ℝ) bddAbove

example : (type_of% @real_ceiling) = FramesCeiling.Real.Statement.pointwise := rfl
example : (type_of% @real_floor_ceiling) = FramesCeiling.Real.Statement.floor := rfl
example : (type_of% @real_sup_ceiling) = FramesCeiling.Real.Statement.supremum := rfl

end RealCeilingProof
