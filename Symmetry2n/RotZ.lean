/-
Rotations about the third axis, and the normal form of a rotation that fixes a unit vector.
-/
module

public import Symmetry2n.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace Symmetry2n

open Matrix

/-- Rotation about `e₃` by the complex number `z` (a rotation when `‖z‖ = 1`). -/
def rotZ (z : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![z.re, -z.im, 0; z.im, z.re, 0; 0, 0, 1]

/-- The north pole. -/
def e3 : V3 := ![0, 0, 1]

lemma rotZ_mul (z w : ℂ) : rotZ z * rotZ w = rotZ (z * w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im] <;> ring

lemma rotZ_one : rotZ 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZ, Matrix.one_apply]

lemma rotZ_pow (z : ℂ) (k : ℕ) : rotZ z ^ k = rotZ (z ^ k) := by
  induction k with
  | zero => simp [rotZ_one]
  | succ k ih => rw [pow_succ, ih, rotZ_mul, pow_succ]

lemma rotZ_injective : Function.Injective rotZ := by
  intro z w h
  have h1 := congrFun (congrFun h 0) 0
  have h2 := congrFun (congrFun h 1) 0
  simp [rotZ] at h1 h2
  exact Complex.ext h1 h2

lemma rotZ_e3 (z : ℂ) : rotZ z *ᵥ e3 = e3 := by
  ext i
  fin_cases i <;> simp [rotZ, e3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma rotZ_mulVec (z : ℂ) (x : V3) :
    rotZ z *ᵥ x = ![z.re * x 0 - z.im * x 1, z.im * x 0 + z.re * x 1, x 2] := by
  ext i
  fin_cases i <;> simp [rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

lemma transpose_rotZ_mul_self {z : ℂ} (hz : Complex.normSq z = 1) :
    (rotZ z)ᵀ * rotZ z = 1 := by
  rw [Complex.normSq_apply] at hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> nlinarith

/-- **Normal form.** A rotation (`MᵀM = 1`, `det M = 1`) fixing `e₃` is `rotZ z`, `|z| = 1`. -/
theorem eq_rotZ_of_fix_e3 {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : Mᵀ * M = 1) (hdet : M.det = 1)
    (hfix : M *ᵥ e3 = e3) : ∃ z : ℂ, Complex.normSq z = 1 ∧ M = rotZ z := by
  have c0 : M 0 2 = 0 := by simpa [e3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hfix 0
  have c1 : M 1 2 = 0 := by simpa [e3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hfix 1
  have c2 : M 2 2 = 1 := by simpa [e3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hfix 2
  have o : ∀ i j, ∑ k, M k i * M k j = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun hM i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have o02 := o 0 2
  have o12 := o 1 2
  have o00 := o 0 0
  have o11 := o 1 1
  have o01 := o 0 1
  simp only [Fin.sum_univ_three] at o02 o12 o00 o11 o01
  simp only [c0, c1, c2] at o02 o12
  norm_num at o02 o12 o00 o11 o01
  -- now `M 2 0 = 0`, `M 2 1 = 0`
  rw [o02] at o00 o01
  rw [o12] at o11 o01
  have hd : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    rw [Matrix.det_fin_three, c0, c1, c2, o02, o12]; ring
  rw [hd] at hdet
  have key : (M 1 1 - M 0 0) ^ 2 + (M 0 1 + M 1 0) ^ 2 = 0 := by nlinarith
  have k1 : M 1 1 = M 0 0 := by nlinarith [sq_nonneg (M 1 1 - M 0 0), sq_nonneg (M 0 1 + M 1 0)]
  have k2 : M 0 1 = -M 1 0 := by nlinarith [sq_nonneg (M 1 1 - M 0 0), sq_nonneg (M 0 1 + M 1 0)]
  refine ⟨⟨M 0 0, M 1 0⟩, ?_, ?_⟩
  · rw [Complex.normSq_apply]; simp; nlinarith
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rotZ, c0, c1, c2, o02, o12, k1, k2]

end Symmetry2n
