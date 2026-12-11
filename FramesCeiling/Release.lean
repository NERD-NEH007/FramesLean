import FramesCeiling.Real.Release

namespace FramesCeiling.Release

theorem complex_ceiling : ComplexCeiling := CeilingProof.complex_ceiling
example : (type_of% @CeilingProof.complex_ceiling) = ComplexCeiling := rfl
example : (type_of% @complex_ceiling) = ComplexCeiling := rfl

theorem complex_floor_ceiling : FloorCeiling ℂ := CeilingProof.complex_floor_ceiling
example : (type_of% @CeilingProof.complex_floor_ceiling) = FloorCeiling ℂ := rfl
example : (type_of% @complex_floor_ceiling) = FloorCeiling ℂ := rfl

theorem complex_sup_ceiling : SupCeiling ℂ := CeilingProof.complex_sup_ceiling
example : (type_of% @CeilingProof.complex_sup_ceiling) = SupCeiling ℂ := rfl
example : (type_of% @complex_sup_ceiling) = SupCeiling ℂ := rfl

theorem real_ceiling : RealCeiling := RealCeilingProof.real_ceiling
example : (type_of% @RealCeilingProof.real_ceiling) = RealCeiling := rfl
example : (type_of% @real_ceiling) = RealCeiling := rfl

theorem real_floor_ceiling : FloorCeiling ℝ := RealCeilingProof.real_floor_ceiling
example : (type_of% @RealCeilingProof.real_floor_ceiling) = FloorCeiling ℝ := rfl
example : (type_of% @real_floor_ceiling) = FloorCeiling ℝ := rfl

theorem real_sup_ceiling : SupCeiling ℝ := RealCeilingProof.real_sup_ceiling
example : (type_of% @RealCeilingProof.real_sup_ceiling) = SupCeiling ℝ := rfl
example : (type_of% @real_sup_ceiling) = SupCeiling ℝ := rfl

end FramesCeiling.Release
