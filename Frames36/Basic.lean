/-
Frames36.Basic: symmetry of N, the rank lemma and the link lemma in algebraic form.
Imports the pinned statement; restates nothing in it.
-/
import Frames36.Statement

namespace Frames36

open Matrix

/-- The 3 x 3 determinant of the columns `u, v, w` (expansion along the first row). -/
def det3 (u v w : Fin 3 → ℂ) : ℂ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - v 0 * (u 1 * w 2 - u 2 * w 1) + w 0 * (u 1 * v 2 - u 2 * v 1)

theorem minor_eq_det3 (G : Matrix (Fin 3) (Fin 6) ℂ) (a b c : Fin 6) :
    minor G a b c = det3 (fun r => G r a) (fun r => G r b) (fun r => G r c) := by
  simp only [minor, det3, Matrix.det_fin_three, Matrix.submatrix_apply, id]
  simp
  ring

/-! ### Symmetry of `N` -/

theorem minor_swap12 (G : Matrix (Fin 3) (Fin 6) ℂ) (a b c : Fin 6) :
    minor G b a c = - minor G a b c := by
  rw [minor_eq_det3, minor_eq_det3]; simp only [det3]; ring

theorem minor_swap23 (G : Matrix (Fin 3) (Fin 6) ℂ) (a b c : Fin 6) :
    minor G a c b = - minor G a b c := by
  rw [minor_eq_det3, minor_eq_det3]; simp only [det3]; ring

theorem minor_rep12 (G : Matrix (Fin 3) (Fin 6) ℂ) (a c : Fin 6) : minor G a a c = 0 := by
  rw [minor_eq_det3]; simp only [det3]; ring

theorem N_swap12 (G : Matrix (Fin 3) (Fin 6) ℂ) (a b c : Fin 6) : N G b a c = N G a b c := by
  unfold N; rw [minor_swap12, Complex.normSq_neg]

theorem N_swap23 (G : Matrix (Fin 3) (Fin 6) ℂ) (a b c : Fin 6) : N G a c b = N G a b c := by
  unfold N; rw [minor_swap23, Complex.normSq_neg]

theorem N_rep12 (G : Matrix (Fin 3) (Fin 6) ℂ) (a c : Fin 6) : N G a a c = 0 := by
  simp [N, minor_rep12]

theorem N_nonneg (G : Matrix (Fin 3) (Fin 6) ℂ) (a b c : Fin 6) : 0 ≤ N G a b c :=
  Complex.normSq_nonneg _

/-! ### Rank lemma: `D_ij = |det(h_i, h_j)|^2` (5 x 5) is singular -/

/-- The 2 x 2 determinant of the columns `u, v`. -/
def det2 (u v : Fin 2 → ℂ) : ℂ := u 0 * v 1 - u 1 * v 0

/-- `t = |u|^2` and the three Pauli coordinates `b` of `u u*` (as real polynomials in the real and imaginary parts). -/
noncomputable def tt (u : Fin 2 → ℂ) : ℝ := Complex.normSq (u 0) + Complex.normSq (u 1)
noncomputable def b0 (u : Fin 2 → ℂ) : ℝ := Complex.normSq (u 0) - Complex.normSq (u 1)
def b1 (u : Fin 2 → ℂ) : ℝ := 2 * ((u 0).re * (u 1).re + (u 0).im * (u 1).im)
def b2 (u : Fin 2 → ℂ) : ℝ := 2 * ((u 0).im * (u 1).re - (u 0).re * (u 1).im)

theorem normSq_det2 (u v : Fin 2 → ℂ) :
    Complex.normSq (det2 u v) = (tt u * tt v - (b0 u * b0 v + b1 u * b1 v + b2 u * b2 v)) / 2 := by
  simp only [det2, tt, b0, b1, b2, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im]
  ring

theorem rank_lemma (h : Fin 5 → Fin 2 → ℂ) :
    (Matrix.of fun i j => Complex.normSq (det2 (h i) (h j))).det = 0 := by
  let U : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i k =>
    ![tt (h i) / 2, b0 (h i) / 2, b1 (h i) / 2, b2 (h i) / 2, 0] k
  let V : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun k j =>
    ![tt (h j), - b0 (h j), - b1 (h j), - b2 (h j), 0] k
  have hUV : (Matrix.of fun i j => Complex.normSq (det2 (h i) (h j))) = U * V := by
    ext i j
    simp only [U, V, Matrix.mul_apply, Fin.sum_univ_five, Matrix.of_apply, normSq_det2]
    simp
    ring
  have hU : U.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 4 (fun i => by simp [U])
  rw [hUV, Matrix.det_mul, hU, zero_mul]

/-! ### Link lemma (algebraic form): `c_p det(u, v, c) = det2(h u, h v)` -/

/-- The link map for a column `c` with `c p ≠ 0`, using the two coordinates other than `p` (cyclic order). -/
def hlink (p : Fin 3) (c v : Fin 3 → ℂ) : Fin 2 → ℂ :=
  ![c p * v (p + 1) - v p * c (p + 1), c p * v (p + 2) - v p * c (p + 2)]

theorem link_identity (p : Fin 3) (u v c : Fin 3 → ℂ) :
    c p * det3 u v c = det2 (hlink p c u) (hlink p c v) := by
  fin_cases p <;> simp [det3, det2, hlink] <;> ring

/-- For a column `k` with a nonzero entry, the 5 x 5 link matrix `L_ij = N G (σ i) (σ j) k`, `σ = k.succAbove`,
is singular. -/
theorem link_singular (G : Matrix (Fin 3) (Fin 6) ℂ) (k : Fin 6) (p : Fin 3) (hp : G p k ≠ 0) :
    (Matrix.of fun i j : Fin 5 => N G (k.succAbove i) (k.succAbove j) k).det = 0 := by
  let h : Fin 5 → Fin 2 → ℂ := fun i => hlink p (fun r => G r k) (fun r => G r (k.succAbove i))
  have key : ∀ i j : Fin 5, Complex.normSq (G p k) * N G (k.succAbove i) (k.succAbove j) k =
      Complex.normSq (det2 (h i) (h j)) := by
    intro i j
    have e : G p k * det3 (fun r => G r (k.succAbove i)) (fun r => G r (k.succAbove j)) (fun r => G r k) =
        det2 (h i) (h j) :=
      link_identity p (fun r => G r (k.succAbove i)) (fun r => G r (k.succAbove j)) (fun r => G r k)
    rw [N, minor_eq_det3, ← Complex.normSq_mul, e]
  have hM : Complex.normSq (G p k) • (Matrix.of fun i j : Fin 5 => N G (k.succAbove i) (k.succAbove j) k) =
      Matrix.of fun i j => Complex.normSq (det2 (h i) (h j)) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, key]
  have hd := congrArg Matrix.det hM
  rw [Matrix.det_smul, rank_lemma h, Fintype.card_fin] at hd
  have hc0 : Complex.normSq (G p k) ≠ 0 := by
    simpa [Complex.normSq_eq_zero] using hp
  exact (mul_eq_zero.1 hd).resolve_left (pow_ne_zero 5 hc0)

end Frames36
