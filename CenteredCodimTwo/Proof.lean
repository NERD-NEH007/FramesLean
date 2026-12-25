import CenteredCodimTwo.Optimum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The two frames with exact entries, by the equality case of the optimum with the identity permutation. -/
namespace CenteredCodimTwoProof
open Matrix
open CenteredCodimTwo (minor least parseval centered IsSpacing value equalProj gapBound threeFrame fourFrame)

theorem sqrt_six : √(6 : ℝ) * √6 = 6 := Real.mul_self_sqrt (by norm_num)

theorem sqrt_five : √(5 : ℝ) * √5 = 5 := Real.mul_self_sqrt (by norm_num)

theorem value_one : value 1 = 1 / 6 := by
  rw [value]
  norm_num

theorem value_two : value 2 = 1 / 20 := by
  rw [value]
  norm_num

theorem threeFrame_centered : threeFrame ∈ centered 1 := by
  have h := sqrt_six
  refine mem_centered.mpr ⟨fun a b => ?_, fun a => ?_⟩
  · fin_cases a; fin_cases b
    simp [threeFrame, Fin.sum_univ_succ]
    linear_combination (1 / 6) * h
  · fin_cases a
    simp [threeFrame, Fin.sum_univ_succ]
    ring

theorem threeFrame_gram : threeFrameᴴ * threeFrame = equalProj 1 := by
  have h := sqrt_six
  ext i j
  rw [gram_apply]
  fin_cases i <;> fin_cases j <;> simp [threeFrame, equalProj] <;>
    first | linear_combination (1 / 36) * h | linear_combination (-1 / 18) * h | linear_combination (1 / 9) * h

theorem threeFrame_spec : threeFrame ∈ centered 1 ∧ least threeFrame = 1 / 6 ∧ value 1 = 1 / 6 :=
  ⟨threeFrame_centered, ((CenteredCodimTwoProof.least_eq_value_iff _ threeFrame_centered).mpr ⟨1, threeFrame_gram⟩).trans value_one, value_one⟩

theorem fourFrame_centered : fourFrame ∈ centered 2 := by
  have h := sqrt_five
  refine mem_centered.mpr ⟨fun a b => ?_, fun a => ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [fourFrame, Fin.sum_univ_succ] <;>
      first | ring1 | linear_combination (1 / 5) * h
  · fin_cases a <;> simp [fourFrame, Fin.sum_univ_succ]

theorem fourFrame_gram : fourFrameᴴ * fourFrame = equalProj 2 := by
  have h := sqrt_five
  ext i j
  rw [gram_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [fourFrame, equalProj] <;>
    first | linear_combination (1 / 100) * h | linear_combination (-1 / 100) * h | linear_combination (3 / 100) * h |
      linear_combination (-3 / 100) * h | linear_combination (9 / 100) * h | linear_combination (-9 / 100) * h

theorem fourFrame_spec : fourFrame ∈ centered 2 ∧ least fourFrame = 1 / 20 ∧ value 2 = 1 / 20 :=
  ⟨fourFrame_centered, ((CenteredCodimTwoProof.least_eq_value_iff _ fourFrame_centered).mpr ⟨1, fourFrame_gram⟩).trans value_two, value_two⟩

end CenteredCodimTwoProof
