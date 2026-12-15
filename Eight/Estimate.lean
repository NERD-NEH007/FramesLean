import Eight.Link

/-! A uniform rational estimate for one link. -/
namespace Eight
noncomputable section

def factor (s : ℝ) := 3/8 * (s-1)^2
def coeff (s : ℝ) := 39/20 - 15/4*(s-283/200)

theorem quartic {s : ℝ} (hs : 1 ≤ s) (h : s ≤ 183/100) :
    (factor s + coeff s)*(s^2 + 3/10*factor s) ≤ 22/5*(1-factor s) := by
  let u := s-29/20
  have lo : -9/20 ≤ u := by unfold u; linarith
  have hi : u ≤ 9/20 := by unfold u; linarith
  have e : u^2 ≤ 81/400 := by nlinarith
  have a := mul_le_mul_of_nonneg_right e (sq_nonneg u)
  have b := mul_le_mul_of_nonneg_right lo (sq_nonneg u)
  have c := sq_nonneg u
  unfold factor coeff
  unfold u at a b c
  linarith only [a,b,c,hs]

theorem Link.estimate {x y b : ℝ} (h : Link x y b)
    (hs : mid x y ≤ 183/100) (ht : dif x y ^ 2 ≤ 3/10) :
    b - mid x y ^ 2 + coeff (mid x y) * dif x y ^ 2 ≤ 11/5 * liftCost x y b := by
  let s := mid x y
  let t := dif x y
  have h1 : 1 ≤ s := h.sum
  have h2 : s ≤ 183/100 := hs
  have h3 : t^2 ≤ 3/10 := ht
  have h4 : b ≤ s^2+t^2 := h.bounds.2
  have h5 : s^2 ≤ b := h.bounds.1
  have h6 : 8/3 ≤ 3+2*s-t^2-b := by
    linarith only [h4, h3, mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1), h2]
  have id : (b-s^2)*(3+2*s-t^2-b) = (s-1)^2*t^2 := h.identity
  have h7 : b-s^2 ≤ factor s*t^2 := by
    unfold factor
    linarith only [id,mul_le_mul_of_nonneg_left h6 (sub_nonneg.mpr h5)]
  have hp : 0 ≤ factor s := by unfold factor; positivity
  have hb : b ≤ s^2 + 3/10*factor s := by
    linarith only [h7,mul_le_mul_of_nonneg_right h3 hp]
  have hf : 0 ≤ factor s + coeff s := by unfold coeff; linarith
  have hh := (mul_le_mul_of_nonneg_left hb hf).trans (quartic h1 h2)
  have aux : (factor s + coeff s)*t^2 ≤ 11/5 * liftCost x y b := by
    have hb' : 0 < b := by linarith [h.b1]
    apply (mul_le_mul_iff_left₀ hb').mp
    have id' : liftCost x y b*b = 2*(s^2+t^2)-2*b := by
      rw [liftCost, sub_mul, div_mul_cancel₀ _ hb'.ne']
      unfold s t mid dif
      ring
    linarith only [id', h7, mul_le_mul_of_nonneg_right hh (sq_nonneg t)]
  change b - s^2 + coeff s * t^2 ≤ _
  linarith only [aux,h7]

end
end Eight
