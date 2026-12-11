import Uniqueness.Orbit

namespace Uniqueness
open Matrix Frames36

private theorem real_coordinate {z : ℂ} (hz : Complex.normSq z = 1) :
    Complex.normSq (z-1) = 2 - 2*z.re := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, sub_zero] at hz ⊢
  linarith only [show (z.re-1)*(z.re-1) = z.re*z.re - 2*z.re + 1 by ring,hz]

theorem unit_at_two {z : ℂ} (hz : Complex.normSq z = 1) (h : Complex.normSq (z-1) = 2) :
    z = Complex.I ∨ z = -Complex.I := by
  have hr : z.re = 0 := by linarith [real_coordinate hz]
  have hh := hz
  rw [Complex.normSq_apply, hr] at hh
  have hp : (z.im-1)*(z.im+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hp with hp | hp
  · left; apply Complex.ext <;> simp [hr]
    linarith
  · right; apply Complex.ext <;> simp [hr]
    linarith

theorem unit_at_three {z : ℂ} (hz : Complex.normSq z = 1) (h : Complex.normSq (z-1) = 3) :
    z = zeta3 ∨ z = star zeta3 := by
  have hr : z.re = -1/2 := by linarith [real_coordinate hz]
  have hh := hz
  rw [Complex.normSq_apply, hr] at hh
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hp : (z.im-Real.sqrt 3/2)*(z.im+Real.sqrt 3/2)=0 := by nlinarith
  rcases mul_eq_zero.mp hp with hp | hp
  · left; apply Complex.ext <;> simp [zeta3, hr]
    linarith
  · right; apply Complex.ext <;> simp [zeta3, hr]
    linarith

def block (a b c d : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![1,1,1;1,a,b;1,c,d]

/-- Cofactor constraints of the normalized Pasch chart force the wrong determinant. -/
theorem pasch_det {a b c d : ℂ}
    (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1)
    (hc : Complex.normSq c = 1) (hd : Complex.normSq d = 1)
    (h1 : Complex.normSq (a-1) = 2) (h2 : Complex.normSq (b-1) = 2)
    (h3 : Complex.normSq (c-1) = 2) (h4 : Complex.normSq (d-1) = 4)
    (h5 : Complex.normSq (c-a) = 4) (h6 : Complex.normSq (b-a) = 4) :
    Complex.normSq (block a b c d).det = 20 := by
  have hr : d.re = -1 := by linarith [real_coordinate hd]
  have hi : d.im = 0 := by rw [Complex.normSq_apply, hr] at hd; nlinarith
  have he : d = -1 := by apply Complex.ext <;> simp [hr,hi]
  have det_formula (x y z w : ℂ) : (block x y z w).det =
      x*w-y*z-(w-y)+(z-x) := by
    rw [Matrix.det_fin_three]
    change 1*x*w - 1*y*z - 1*1*w + 1*y*1 + 1*1*z - 1*x*1 = _
    ring
  rw [det_formula]
  subst d
  rcases unit_at_two ha h1 with rfl|rfl <;> rcases unit_at_two hb h2 with rfl|rfl <;>
    rcases unit_at_two hc h3 with rfl|rfl <;>
    norm_num [Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at *

/-- The six cofactor moduli adjacent to the dephased row or column determine the Fourier block. -/
theorem two_triple_chart {a b c d : ℂ}
    (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1)
    (hc : Complex.normSq c = 1) (hd : Complex.normSq d = 1)
    (h1 : Complex.normSq (a-1) = 3) (h2 : Complex.normSq (b-1) = 3)
    (h3 : Complex.normSq (c-1) = 3) (h4 : Complex.normSq (d-1) = 3)
    (h5 : Complex.normSq (c-a) = 3) (h6 : Complex.normSq (b-a) = 3)
    (h7 : Complex.normSq (d-b) = 3) :
    (a = zeta3 ∧ b = star zeta3 ∧ c = star zeta3 ∧ d = zeta3) ∨
    (a = star zeta3 ∧ b = zeta3 ∧ c = zeta3 ∧ d = star zeta3) := by
  rcases unit_at_three ha h1 with rfl|rfl <;> rcases unit_at_three hb h2 with rfl|rfl <;>
    rcases unit_at_three hc h3 with rfl|rfl <;> rcases unit_at_three hd h4 with rfl|rfl <;>
    simp_all
end Uniqueness
