import Eight.Circle

/-! A rational circle bound and a separated annulus test. -/
namespace Eight.Circle
noncomputable section
open Finset

def sevenPoly (t : ℝ) := (100*t-62)*(40*t^2+45*t+8)^2

theorem seven_expansion (z : ℂ) (hz : ‖z‖ = 1) :
    sevenPoly z.re = 47217 + 94235*z.re + 83785*(z^2).re + 60825*(z^3).re +
      32600*(z^4).re + 10000*(z^5).re := by
  have h : z.re*z.re + z.im*z.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz,one_pow]
  have e (n : ℕ) : z^(n+1) = z^n*z := pow_succ _ _
  simp only [sevenPoly,show z^5 = z^4*z from e 4,show z^4 = z^3*z from e 3,
    show z^3 = z^2*z from e 2,pow_two,Complex.mul_re,Complex.mul_im]
  ring_nf
  nlinarith only [h,congrArg (fun t => t*z.re^2) h,congrArg (fun t => t*z.im^2) h,
    congrArg (fun t => t*z.re) h,congrArg (fun t => t*z.re^3) h,
    congrArg (fun t => t*z.re*z.im^2) h]

theorem seven (s : Finset Site) (hc : s.card = 7) (z : Site → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ 31/50 < (z i * star (z j)).re := by
  by_contra! bad
  have e (i) (hi : i ∈ s) (j) (hj : j ∈ s) :=
    seven_expansion (z i * star (z j)) (by simp [hz _ hi,hz _ hj])
  have h := Finset.sum_congr (s₁ := s) rfl fun i hi => Finset.sum_congr rfl (e i hi)
  have h1 := moment s z 1
  simp only [pow_one] at h1
  simp only [sum_add_distrib,← mul_sum,moment,h1,sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat] at h
  have row (i) (hi : i ∈ s) : ∑ j ∈ s, sevenPoly (z i * star (z j)).re ≤ 328662 := by
    have up : (∑ j ∈ s, sevenPoly (z i * star (z j)).re) ≤
        ∑ j ∈ s, if j=i then (328662 : ℝ) else 0 := by
      apply sum_le_sum
      intro j hj
      split
      · subst j
        rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,hz i hi]
        norm_num [sevenPoly]
      · rename_i ne
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [bad i hi j hj (Ne.symm ne)]) (sq_nonneg _)
    simpa only [sum_ite_eq',hi,if_true] using up
  have ub := sum_le_sum row
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat] at ub
  linarith only [ub,h,sq_nonneg ‖∑ i ∈ s, z i‖,sq_nonneg ‖∑ i ∈ s, z i^2‖,
    sq_nonneg ‖∑ i ∈ s, z i^3‖,sq_nonneg ‖∑ i ∈ s, z i^4‖,sq_nonneg ‖∑ i ∈ s, z i^5‖]

private theorem annulus_step {x y : ℝ} (lx : 19/10 ≤ x) (ux : x ≤ 393/50)
    (ly : 19/10 ≤ y) (uy : y ≤ 393/50) : x^2+y^2 - 2*x*y*(31/50) ≤ 47 := by
  linarith only [mul_nonneg (sub_nonneg.mpr lx) (sub_nonneg.mpr ux),
    mul_nonneg (sub_nonneg.mpr ly) (sub_nonneg.mpr uy),
    mul_nonneg (sub_nonneg.mpr ux) (sub_nonneg.mpr uy),ux,uy]

theorem annulus (s : Finset Site) (hc : s.card = 7) (z : Site → ℂ)
    (rad : ∀ i ∈ s, 19/10 ≤ ‖z i‖ ∧ ‖z i‖ ≤ 393/50) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ‖z i - z j‖^2 < 47 := by
  let w := fun i => ‖z i‖
  let y := fun i => z i / (w i : ℂ)
  have pos (i) (hi : i ∈ s) : 0 < w i := by unfold w; linarith only [(rad i hi).1]
  have hy (i) (hi : i ∈ s) : ‖y i‖ = 1 := by
    unfold y
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pos _ hi)]
    exact div_self (pos _ hi).ne'
  have rep (i) (hi : i ∈ s) : z i = (w i:ℂ)*y i :=
    (mul_div_cancel₀ (z i) (Complex.ofReal_ne_zero.mpr (pos _ hi).ne')).symm
  obtain ⟨i,hi,j,hj,ne,p⟩ := seven s hc y hy
  have h := mul_lt_mul_of_pos_left p (mul_pos (pos i hi) (pos j hj))
  have eq : z i * star (z j) = ((w i * w j : ℝ) : ℂ) * (y i * star (y j)) := by
    rw [rep _ hi,rep _ hj,star_mul,Complex.ofReal_mul,show star (w j:ℂ) = (w j:ℂ) by simp]
    ring
  have dot : (z i * star (z j)).re = w i * w j * (y i * star (y j)).re := by
    rw [eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have dist : ‖z i-z j‖^2 = w i^2+w j^2 - 2*(z i * star (z j)).re := by
    unfold w
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  refine ⟨i,hi,j,hj,ne,?_⟩
  have b := annulus_step (rad i hi).1 (rad i hi).2 (rad j hj).1 (rad j hj).2
  unfold w at *
  linarith only [dist,dot,h,b]

end
end Eight.Circle
