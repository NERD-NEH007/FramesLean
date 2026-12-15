import Eight.Stationary

/-! A fourth-degree trigonometric bound for six unit complex numbers. -/
namespace Eight.Circle
noncomputable section
open Finset

def poly (t : ℝ) : ℝ := (t-1/2)*(t+1)*(t+1/2)^2

theorem expansion (z : ℂ) (hz : ‖z‖ = 1) :
    8 * poly z.re = 3 + 6*z.re + 5*(z^2).re + 3*(z^3).re + (z^4).re := by
  have h : z.re*z.re + z.im*z.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz,one_pow]
  have e (n : ℕ) : z^(n+1) = z^n*z := pow_succ _ _
  simp only [poly, show z^4 = z^3*z from e 3, show z^3 = z^2*z from e 2,pow_two,
    Complex.mul_re,Complex.mul_im]
  ring_nf
  nlinarith only [h,congrArg (fun t => t*z.re^2) h, congrArg (fun t => t*z.im^2) h,
    congrArg (fun t => t*z.re) h]

theorem moment (s : Finset Site) (z : Site → ℂ) (n : ℕ) :
    (∑ i ∈ s, ∑ j ∈ s, ((z i * star (z j))^n).re) = ‖∑ i ∈ s, z i^n‖^2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
    ← Complex.mul_conj,← Complex.star_def,star_sum, sum_mul]
  simp only [mul_sum,Complex.re_sum,mul_pow,star_pow]

theorem lower (s : Finset Site) (hc : s.card = 6) (z : Site → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    108 + 6*‖∑ i ∈ s, z i‖^2 ≤ 8 * ∑ i ∈ s, ∑ j ∈ s, poly (z i * star (z j)).re := by
  have e (i) (hi : i ∈ s) (j) (hj : j ∈ s) :=
    expansion (z i * star (z j)) (by simp [hz _ hi,hz _ hj])
  have h := Finset.sum_congr (s₁ := s) rfl fun i hi => Finset.sum_congr rfl (e i hi)
  have h1 := moment s z 1
  simp only [pow_one] at h1
  simp only [sum_add_distrib,← mul_sum, moment,h1,sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat] at h
  linarith only [h,sq_nonneg ‖∑ i ∈ s, z i^2‖,sq_nonneg ‖∑ i ∈ s, z i^3‖,sq_nonneg ‖∑ i ∈ s, z i^4‖]

theorem point {t e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) (ht : -1 ≤ t) (hb : 2*t ≤ 1+e/2) :
    poly t ≤ 175/256*e := by
  have h : t ≤ 3/4 := by linarith
  have hh : (t+1/2)^2 ≤ 25/16 := by nlinarith
  have u : 0 ≤ (t+1)*(t+1/2)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have v : (t+1)*(t+1/2)^2 ≤ 175/64 := by
    linarith only [hh,mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (t+1/2))]
  unfold poly
  linarith only [mul_le_mul_of_nonneg_right hb u,mul_le_mul_of_nonneg_left v he]

theorem upper (s : Finset Site) (hc : s.card = 6) (z : Site → ℂ) (e : Site → ℝ)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) (he : ∀ i ∈ s, 0 ≤ e i) (small : ∑ i ∈ s, e i ≤ 1)
    (pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2*(z i * star (z j)).re ≤ 1+(e i+e j)/2) :
    ‖∑ i ∈ s, z i‖^2 ≤ 875/96 * ∑ i ∈ s, e i := by
  have row (i) (hi : i ∈ s) :
      (∑ j ∈ s, poly (z i * star (z j)).re) ≤
      ∑ j ∈ s, (175/256*(e i+e j) + if j=i then 9/4-175/128*e i else 0) := by
    apply sum_le_sum
    intro j hj
    split
    · subst j
      rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,hz _ hi]
      unfold poly
      norm_num
      linarith
    · rename_i ne
      rw [add_zero]
      have b : e i + e j ≤ 1 := by
        rw [← sum_pair (Ne.symm ne)]
        exact (sum_le_sum_of_subset_of_nonneg (show ({i,j} : Finset Site) ⊆ s from insert_subset hi (singleton_subset_iff.mpr hj))
          (fun k hk _ => he _ hk)).trans small
      have t : -1 ≤ (z i * star (z j)).re := by
        have ha := Complex.abs_re_le_norm (z i * star (z j))
        rw [norm_mul,norm_star,hz _ hi,hz _ hj,one_mul] at ha
        exact (abs_le.mp ha).1
      exact point (add_nonneg (he _ hi) (he _ hj)) b t (pair i hi j hj (Ne.symm ne))
  have h := sum_le_sum row
  have eq (i) (hi : i ∈ s) : (∑ j ∈ s, (if j=i then (9:ℝ)/4-175/128*e i else 0)) =
      9/4-175/128*e i := by simp [hi]
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [sum_congr rfl eq] at h
  simp only [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat] at h
  linarith only [h,lower s hc z hz]

end
end Eight.Circle
