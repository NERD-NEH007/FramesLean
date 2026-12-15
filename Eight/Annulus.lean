import Eight.Orientations
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! A radius-sensitive angular separation estimate for six points in a plane. -/
namespace Eight.Annulus
noncomputable section
open Real

def F (h x y : ℝ) := 1 - x^2 - y^2 + 2*x*y*(1/2 + h*(x^2+y^2-43/25))

variable {x y h : ℝ}

theorem interp (_hl : 33/250 ≤ h) (hu : h ≤ 33/200)
    (xl : 11/25 ≤ x) (xu : x ≤ 28/25) (yl : 11/25 ≤ y) (yu : y ≤ 28/25)
    (a : 0 < F h (11/25) y) (b : 0 < F h (28/25) y) : 0 < F h x y := by
  have bound : 2*h*y*(11/25+28/25+x) ≤ 2*(33/200)*(28/25)*(11/25+28/25+28/25) :=
    mul_le_mul (mul_le_mul (by linarith only [hu]) yu (by linarith only [yl]) (by norm_num))
      (by linarith only [xu]) (by linarith only [xl]) (by norm_num)
  have delta : 0 ≤ 1-2*h*y*(11/25+28/25+x) := by linarith only [bound]
  have err := mul_nonneg (mul_nonneg (sub_nonneg.mpr xl) (sub_nonneg.mpr xu)) delta
  have pos : 0 < (28/25-x)*F h (11/25) y + (x-11/25)*F h (28/25) y := by
    rcases xl.eq_or_lt with he|he
    · rw [← he]
      linarith only [a]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr xu) a.le)
      (mul_pos (sub_pos.mpr he) b)
  unfold F at *
  linarith only [pos,err]

theorem chord (hl : 33/250 ≤ h) (hu : h ≤ 33/200)
    (xl : 11/25 ≤ x) (xu : x ≤ 28/25) (yl : 11/25 ≤ y) (yu : y ≤ 28/25) :
    0 < F h x y := by
  have comm (i j) : F h i j = F h j i := by unfold F; ring
  apply interp hl hu xl xu yl yu
  · rw [comm]
    apply interp hl hu yl yu (by norm_num) (by norm_num)
    all_goals unfold F; linarith only [hl,hu]
  rw [comm]
  apply interp hl hu yl yu (by norm_num) (by norm_num)
  all_goals unfold F; linarith only [hl,hu]

private theorem trig {t : ℝ} (ht : 0 ≤ t) (u : t ≤ 1/4) :
    1 - 3/5*t^2 ≤ cos t ∧ 247/250*t ≤ sin t ∧ sin t ≤ t := by
  have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht]; linarith
  have hc := Real.cos_bound ht'
  have hs := Real.sin_bound ht'
  rw [abs_of_nonneg ht] at hc hs
  have v : t^4 ≤ t^2 := by
    exact pow_le_pow_of_le_one ht (by linarith) (by decide)
  have w : t^5 ≤ t^3 := by
    exact pow_le_pow_of_le_one ht (by linarith) (by decide)
  refine ⟨by linarith only [(abs_le.mp hc).1,v,sq_nonneg t],?_,?_⟩
  · have j : t^3 ≤ t*(1/4)^2 := by
      rw [show t^3 = t*t^2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht u 2) ht
    have k : t^5 ≤ t^3*(1/4)^2 := by
      rw [show t^5 = t^3*t^2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht u 2) (by positivity)
    linarith only [(abs_le.mp hs).1,k,j,ht]
  linarith only [(abs_le.mp hs).2,w,pow_nonneg ht 3]

private theorem root : 86/100 ≤ √3/2 ∧ √3/2 ≤ 87/100 := by
  constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]

theorem up {t : ℝ} (ht : 0 ≤ t) (u : t ≤ 1/4) :
    1/2 - t ≤ cos (π/3+t) := by
  rw [cos_add,cos_pi_div_three,sin_pi_div_three]
  obtain ⟨c,_,s⟩ := trig ht u
  linarith only [c,ht,mul_nonneg ht (sub_nonneg.mpr u),
    mul_le_mul_of_nonneg_left s (show 0 ≤ √3/2 by positivity),
    mul_le_mul_of_nonneg_right root.2 ht]

theorem down {t : ℝ} (ht : 0 ≤ t) (u : t ≤ 3/20) :
    1/2 + 4/5*t ≤ cos (π/3-t) := by
  rw [cos_sub,cos_pi_div_three,sin_pi_div_three]
  obtain ⟨c,s,_⟩ := trig ht (by linarith)
  linarith only [c,ht,mul_nonneg ht (sub_nonneg.mpr u),
    mul_le_mul_of_nonneg_left s (show 0 ≤ √3/2 by positivity),
    mul_le_mul_of_nonneg_right root.1 ht]

end
end Eight.Annulus
