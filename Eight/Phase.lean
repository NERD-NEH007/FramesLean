import Eight.Stationary

/-! Projective two-pole coordinates without choosing arguments. -/
namespace Eight
noncomputable section
open Finset

theorem plucker (a b u v : Col) :
    wedge a u*wedge b v - wedge a v*wedge b u = wedge a b*wedge u v := by
  unfold wedge
  ring

theorem phase_product (a b u v : Col) :
    2*((wedge a u * star (wedge b u)) * star (wedge a v * star (wedge b v))).re =
    readSq a u*readSq b v + readSq a v*readSq b u - readSq a b*readSq u v := by
  have e (x y : ℂ) :
      Complex.normSq (x-y) = Complex.normSq x + Complex.normSq y - 2*(x * star y).re := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.star_def,Complex.mul_re,
      Complex.conj_re,Complex.conj_im]
    ring
  have k := e (wedge a u*wedge b v) (wedge a v*wedge b u)
  rw [plucker] at k
  simp only [map_mul,star_mul] at k
  have hh : wedge a u * star (wedge b u) * star (wedge a v * star (wedge b v)) =
      wedge a u * wedge b v * (star (wedge b u) * star (wedge a v)) := by
    rw [star_mul,star_star]; ring
  rw [hh]
  unfold readSq
  linarith only [k]

def poles (f : Family) (i j x : Site) : ℂ :=
  ((opt:ℂ)⁻¹) * (wedge (f i) (f x) * star (wedge (f j) (f x)))

theorem phase_all (f : Family) (X : Stationary)
    (eq : ∀ i j, X.d i j * opt = readSq (f i) (f j))
    (i j : Site) (x y : Site) :
    2*(poles f i j x * star (poles f i j y)).re =
      X.d i x*X.d j y + X.d i y*X.d j x - X.d i j * X.d x y := by
  have hp := opt_pos
  have e := phase_product (f i) (f j) (f x) (f y)
  simp only [← eq] at e
  have q (a b : ℂ) :
      (((opt:ℂ)⁻¹*a) * star ((opt:ℂ)⁻¹*b)).re = opt⁻¹ * opt⁻¹ * (a * star b).re := by
    rw [← Complex.ofReal_inv,star_mul,show star ((opt⁻¹:ℝ):ℂ) = ((opt⁻¹:ℝ):ℂ) by simp,
      show (↑(opt⁻¹):ℂ)*a*(star b*(↑(opt⁻¹):ℂ)) = (↑(opt⁻¹):ℂ)*((↑(opt⁻¹):ℂ)*(a * star b)) by ring]
    simp [Complex.mul_re, mul_assoc]
  unfold poles
  rw [q]
  field_simp
  linarith only [e]

theorem phase_raw (f : Family) (X : Stationary)
    (eq : ∀ i j, X.d i j * opt = readSq (f i) (f j))
    {i j : Site} (edge : X.d i j = 1) (x y : Site) :
    2*(poles f i j x * star (poles f i j y)).re =
      X.d i x*X.d j y + X.d i y*X.d j x - X.d x y := by
  simpa only [edge,one_mul] using phase_all f X eq i j x y

theorem phase_mass (X : Stationary) (z : Site → ℂ) {i j : Site}
    (h : ∀ x y, 2*(z x * star (z y)).re =
      X.d i x*X.d j y + X.d i y*X.d j x - X.d x y) :
    ‖∑ x, z x‖^2 = X.r i*X.r j - X.S := by
  have e := sum_congr (s₁ := univ) rfl fun x _ =>
    sum_congr (s₁ := univ) rfl fun y _ => h x y
  have c : (∑ x, ∑ y, (z x * star (z y)).re) = ‖∑ x, z x‖^2 := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj,← Complex.star_def,star_sum,sum_mul]
    simp only [mul_sum,Complex.re_sum]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,X.rows,X.total] at e
  linarith only [e,c]

end
end Eight
