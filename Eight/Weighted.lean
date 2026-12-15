import Eight.Circle

/-! Convert a six-point phase estimate to a bound on the actual weighted sum. -/
namespace Eight.Circle
noncomputable section
open Finset

private theorem phase_step {p q a b u v t : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hu' : u^2=p*q) (hv' : v^2=a*b)
    (h : 2*(u*v*t) ≤ p*b+a*q-1) : 2*t ≤ 1+((p+q-2)+(a+b-2))/2 := by
  let r := 1+((p+q-2)+(a+b-2))/2
  have hp' : 1 ≤ p*b := one_le_mul_of_one_le_of_one_le hp hb
  have hq' : 1 ≤ a*q := one_le_mul_of_one_le_of_one_le ha hq
  have h1 : p*b+a*q-1 ≤ (u*v)^2 := by
    rw [mul_pow,hu',hv']
    linarith only [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq')]
  have h2 : p*b+a*q-1 ≤ r^2 := by
    unfold r
    linarith only [sq_nonneg (p+q-a-b), mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr ha),
      mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hb)]
  have h3 : 0 < u*v := mul_pos (by linarith) (by linarith)
  change 2*t ≤ r
  apply (mul_le_mul_iff_right₀ h3).mp
  rcases le_total (u*v) r with h4|h4
  · linarith only [h,h1,mul_le_mul_of_nonneg_left h4 h3.le]
  · linarith only [h,h2,mul_le_mul_of_nonneg_left h4 (show 0 ≤ r by unfold r;linarith)]

theorem weighted (s : Finset Site) (hc : s.card = 6) (p q : Site → ℝ) (z : Site → ℂ)
    (hp : ∀ i ∈ s, 1 ≤ p i) (hq : ∀ i ∈ s, 1 ≤ q i)
    (mass : ∀ i ∈ s, ‖z i‖^2 = p i*q i)
    (pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2*(z i * star (z j)).re ≤ p i*q j + p j*q i - 1)
    (small : ∑ i ∈ s, (p i + q i - 2) ≤ 1) :
    ‖∑ i ∈ s, z i‖^2 ≤ 25/2 * ∑ i ∈ s, (p i + q i - 2) := by
  let e := fun i => p i + q i - 2
  let E := ∑ i ∈ s, e i
  let w := fun i => ‖z i‖
  let y := fun i => z i / (w i : ℂ)
  have he (i) (hi : i ∈ s) : 0 ≤ e i := by unfold e; linarith [hp i hi,hq i hi]
  have hw (i) (hi : i ∈ s) : 1 ≤ w i := by
    have h := one_le_mul_of_one_le_of_one_le (hp i hi) (hq i hi)
    unfold w
    nlinarith [mass i hi,norm_nonneg (z i)]
  have pos (i) (hi : i ∈ s) : 0 < w i := by linarith [hw i hi]
  have hy (i) (hi : i ∈ s) : ‖y i‖ = 1 := by
    unfold y
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (pos _ hi)]
    exact div_self (pos _ hi).ne'
  have rep (i) (hi : i ∈ s) : z i = (w i:ℂ)*y i :=
    (mul_div_cancel₀ (z i) (Complex.ofReal_ne_zero.mpr (pos _ hi).ne')).symm
  have hpair (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hne : i ≠ j) :
      2*(y i * star (y j)).re ≤ 1+(e i+e j)/2 := by
    apply phase_step (hp i hi) (hq i hi) (hp j hj) (hq j hj) (hw i hi) (hw j hj)
      (mass i hi) (mass j hj)
    have h := pair i hi j hj hne
    have eq : z i * star (z j) = ((w i * w j : ℝ) : ℂ) * (y i * star (y j)) := by
      rw [rep _ hi,rep _ hj,star_mul,Complex.ofReal_mul,show star (w j:ℂ) = (w j:ℂ) by simp]
      ring
    rw [eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
    exact h
  have hb : ‖∑ i ∈ s, y i‖^2 ≤ 875/96 * E := upper s hc y e hy he small hpair
  have err : ‖∑ i ∈ s, z i - ∑ i ∈ s, y i‖ ≤ E/2 := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    unfold E
    rw [sum_div]
    apply sum_le_sum
    intro i hi
    have eq : z i - y i = ((w i - 1:ℝ):ℂ)*y i := by rw [rep i hi]; push_cast;ring
    rw [eq,norm_mul,hy i hi,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hw _ hi))]
    have hh : 4*(w i)^2 ≤ (p i+q i)^2 := by
      have em : w i ^ 2 = p i*q i := mass _ hi
      nlinarith only [em,sq_nonneg (p i-q i)]
    unfold e
    nlinarith only [hh,hp i hi,hq i hi,hw i hi]
  have n : 0 ≤ E := sum_nonneg he
  have m : E ≤ 1 := small
  let A := ‖∑ i ∈ s, y i‖
  have t : ‖∑ i ∈ s, z i‖ ≤ A + E/2 := by
    have h := norm_add_le (∑ i ∈ s, z i - ∑ i ∈ s, y i) (∑ i ∈ s, y i)
    rw [sub_add_cancel] at h
    unfold A
    linarith
  have H : A^2 ≤ 875/96 * E := hb
  change _ ≤ 25/2 * E
  linarith only [pow_le_pow_left₀ (norm_nonneg _) t 2,H,n,sq_nonneg (A-3*E),
    mul_nonneg n (sub_nonneg.mpr m)]

end
end Eight.Circle
