import TwoRowLower.Statement
import TwoRowLower.Seven
import TwoRowLower.Nine

/-! The S2 results in the form of the pinned statements of `TwoRowLower/Statement.lean`. -/
namespace TwoRowLower.Release
open FramesCeiling

theorem seven_lower : 1 / (25 + 2 * Real.sqrt 5) ≤ M ℂ 2 7 := _root_.TwoRowLower.seven_lower
theorem nine_root : ∃! R : ℝ, 1 < R ∧ (R - 1) ^ 4 = 2 * R ^ 2 := _root_.TwoRowLower.nine_root
theorem nine_lower : ∀ R : ℝ, 1 < R → (R - 1) ^ 4 = 2 * R ^ 2 →
    1 / (4 * (1 + R) + 16 * (2 + Real.sqrt 2 / 2)) ≤ M ℂ 2 9 := _root_.TwoRowLower.nine_lower

example : type_of% seven_lower = Statement.seven_lower := rfl
example : type_of% nine_root = Statement.nine_root := rfl
example : type_of% nine_lower = Statement.nine_lower := rfl

end TwoRowLower.Release
