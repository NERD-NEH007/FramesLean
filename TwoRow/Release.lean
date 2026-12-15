import TwoRow.Statement
import TwoRow.Small
import TwoRow.Additional
import TwoRow.Multiplicities

/-! The two-row results in the form of the pinned statements of `TwoRow/Statement.lean`. -/
namespace TwoRow.Release
open Matrix FramesCeiling TwoRow.Statement

theorem M_two : M ℂ 2 2 = 1 := _root_.TwoRow.M_two
theorem M_three : M ℂ 2 3 = 1/3 := _root_.TwoRow.M_three
theorem M_four : M ℂ 2 4 = 1/6 := _root_.TwoRow.M_four
theorem M_six : M ℂ 2 6 = 1/18 := _root_.TwoRow.M_six
theorem M_twelve : M ℂ 2 12 = (5 - Real.sqrt 5)/360 := _root_.TwoRow.M_twelve

theorem six_pointwise :
    ∀ F : Matrix (Fin 2) (Fin 6) ℂ, F * Fᴴ = 1 → minDet F (by decide) ≤ 1/18 :=
  fun F h => _root_.TwoRow.six_pointwise F h

theorem twelve_pointwise :
    ∀ F : Matrix (Fin 2) (Fin 12) ℂ, F * Fᴴ = 1 → minDet F (by decide) ≤ (5 - Real.sqrt 5)/360 :=
  fun F h => _root_.TwoRow.twelve_pointwise F h

theorem six_attained :
    ∃ F : Matrix (Fin 2) (Fin 6) ℂ, F * Fᴴ = 1 ∧ minDet F (by decide) = 1/18 ∧ ∀ i, colEnergy F i = 1/3 := by
  obtain ⟨F, hF, hm, he⟩ := _root_.TwoRow.six_attained
  refine ⟨F, hF, hm, fun i => ?_⟩
  simpa only [colEnergy, Complex.sq_norm, CeilingProof.energy, Fin.sum_univ_two] using he i

theorem twelve_attained :
    ∃ F : Matrix (Fin 2) (Fin 12) ℂ, F * Fᴴ = 1 ∧ minDet F (by decide) = (5 - Real.sqrt 5)/360 ∧
      ∀ i, colEnergy F i = 1/6 := by
  obtain ⟨F, hF, hm, he⟩ := _root_.TwoRow.twelve_attained
  refine ⟨F, hF, hm, fun i => ?_⟩
  simpa only [colEnergy, Complex.sq_norm, CeilingProof.energy, Fin.sum_univ_two] using he i

theorem eight_lower : (4 - Real.sqrt 2)/112 ≤ M ℂ 2 8 := _root_.TwoRow.eight_lower
theorem eight_upper : M ℂ 2 8 ≤ 137/5684 := _root_.TwoRow.eight_upper
theorem eleven_lower : (5 - Real.sqrt 5)/300 ≤ M ℂ 2 11 := _root_.TwoRow.eleven_lower
theorem eleven_upper : M ℂ 2 11 ≤ 36/3685 := _root_.TwoRow.eleven_upper

theorem six_counts :
    ∀ F : Matrix (Fin 2) (Fin 6) ℂ, F * Fᴴ = 1 → 1/18 ≤ minDet F (by decide) →
      ∀ i, colEnergy F i = 1/3 ∧ count F i (1/18) = 4 ∧ count F i (1/9) = 1 := by
  intro F hp h i
  refine ⟨?_, _root_.TwoRow.six_counts F hp h i⟩
  simpa only [colEnergy, Complex.sq_norm, CeilingProof.energy, Fin.sum_univ_two] using
    (_root_.TwoRow.six_rigidity F hp h).1 i

theorem twelve_counts :
    ∀ F : Matrix (Fin 2) (Fin 12) ℂ, F * Fᴴ = 1 → (5 - Real.sqrt 5)/360 ≤ minDet F (by decide) →
      ∀ i, colEnergy F i = 1/6 ∧ count F i ((5 - Real.sqrt 5)/360) = 5 ∧
        count F i ((5 + Real.sqrt 5)/360) = 5 ∧ count F i (1/36) = 1 := by
  intro F hp h i
  refine ⟨?_, _root_.TwoRow.twelve_counts F hp h i⟩
  simpa only [colEnergy, Complex.sq_norm, CeilingProof.energy, Fin.sum_univ_two] using
    (_root_.TwoRow.twelve_rigidity F hp h).1 i

example : (type_of% @TwoRow.Release.M_two) = TwoRow.Statement.M_two := rfl
example : (type_of% @TwoRow.Release.M_three) = TwoRow.Statement.M_three := rfl
example : (type_of% @TwoRow.Release.M_four) = TwoRow.Statement.M_four := rfl
example : (type_of% @TwoRow.Release.M_six) = TwoRow.Statement.M_six := rfl
example : (type_of% @TwoRow.Release.M_twelve) = TwoRow.Statement.M_twelve := rfl
example : (type_of% @TwoRow.Release.six_pointwise) = TwoRow.Statement.six_pointwise := rfl
example : (type_of% @TwoRow.Release.twelve_pointwise) = TwoRow.Statement.twelve_pointwise := rfl
example : (type_of% @TwoRow.Release.six_attained) = TwoRow.Statement.six_attained := rfl
example : (type_of% @TwoRow.Release.twelve_attained) = TwoRow.Statement.twelve_attained := rfl
example : (type_of% @TwoRow.Release.eight_lower) = TwoRow.Statement.eight_lower := rfl
example : (type_of% @TwoRow.Release.eight_upper) = TwoRow.Statement.eight_upper := rfl
example : (type_of% @TwoRow.Release.eleven_lower) = TwoRow.Statement.eleven_lower := rfl
example : (type_of% @TwoRow.Release.eleven_upper) = TwoRow.Statement.eleven_upper := rfl
example : (type_of% @TwoRow.Release.six_counts) = TwoRow.Statement.six_counts := rfl
example : (type_of% @TwoRow.Release.twelve_counts) = TwoRow.Statement.twelve_counts := rfl

end TwoRow.Release
