/-
FramesTau.StatementChecks2 (proved, no sorry): tau* = 1/2 - 1/sqrt 6 is positive and tau* (1 - tau*) = 1/12.
-/
import FramesTau.StatementChecks
import Mathlib.Tactic.Linarith

namespace FramesTau

/-- `τ* = 1/2 - 1/√6` is positive and `τ* (1 - τ*) = 1/12`. -/
theorem tau_star_spec :
    0 < (1 / 2 - 1 / Real.sqrt 6) ∧ (1 / 2 - 1 / Real.sqrt 6) * (1 - (1 / 2 - 1 / Real.sqrt 6)) = 1 / 12 := by
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs : 2 < Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6]
  have hi : (1 / Real.sqrt 6) ^ 2 = 1 / 6 := by rw [div_pow, h6]; norm_num
  refine ⟨?_, ?_⟩
  · have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hs
    linarith
  · have e : (1 / 2 - 1 / Real.sqrt 6) * (1 - (1 / 2 - 1 / Real.sqrt 6)) = 1 / 4 - (1 / Real.sqrt 6) ^ 2 := by ring
    rw [e, hi]; norm_num

end FramesTau
