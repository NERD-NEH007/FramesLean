import Eight.Statement
import Eight.Results

/-! The eight-column results in the form of the pinned statements of `Eight/Statement.lean`. -/
namespace Eight.Release
open Matrix

theorem global_bounds :
    (4 - Real.sqrt 2)/112 ≤ FramesCeiling.M ℂ 2 8 ∧ FramesCeiling.M ℂ 2 8 < 753/31250 :=
  _root_.Eight.global_bounds

theorem strict_improvement : (753 : ℝ)/31250 < 137/5684 := _root_.Eight.strict_improvement

theorem contact_maximum : IsGreatest Eight.Statement.contactFloors ((4 - Real.sqrt 2)/112) :=
  _root_.Eight.contact_maximum

theorem global_iff :
    FramesCeiling.M ℂ 2 8 = (4 - Real.sqrt 2)/112 ↔ Eight.Statement.HasPatternOptimizer :=
  _root_.Eight.global_iff

theorem reduction :
    (4 - Real.sqrt 2)/112 < FramesCeiling.M ℂ 2 8 →
      ∃ F : Matrix (Fin 2) (Fin 8) ℂ, F * Fᴴ = 1 ∧ FramesCeiling.minDet F (by decide) = FramesCeiling.M ℂ 2 8 ∧
        (4 - Real.sqrt 2)/112 < FramesCeiling.minDet F (by decide) ∧
        FramesCeiling.minDet F (by decide) < 753/31250 ∧
        ¬ Eight.Statement.Pattern F (FramesCeiling.minDet F (by decide)) :=
  fun h => _root_.Eight.reduction h

theorem M_attained :
    ∀ d n : ℕ, ∀ hd : d ≤ n, ∃ G : Matrix (Fin d) (Fin n) ℂ, G * Gᴴ = 1 ∧
      FramesCeiling.minDet G hd = FramesCeiling.M ℂ d n :=
  fun _ _ hd => _root_.Strict37.M_attained hd

example : (type_of% @Eight.Release.global_bounds) = Eight.Statement.global_bounds := rfl
example : (type_of% @Eight.Release.strict_improvement) = Eight.Statement.strict_improvement := rfl
example : (type_of% @Eight.Release.contact_maximum) = Eight.Statement.contact_maximum := rfl
example : (type_of% @Eight.Release.global_iff) = Eight.Statement.global_iff := rfl
example : (type_of% @Eight.Release.reduction) = Eight.Statement.reduction := rfl
example : (type_of% @Eight.Release.M_attained) = Eight.Statement.M_attained := rfl

end Eight.Release
