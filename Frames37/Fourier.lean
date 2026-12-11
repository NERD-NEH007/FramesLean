module
public import Frames37.Statement
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
The three selected Fourier rows are orthogonal. Their normalization is Parseval.
-/

@[expose] public section

namespace Frames37
open Matrix
open scoped ComplexConjugate

theorem fourier_entry (i : Fin 3) (j : Fin 7) :
    F i j = scale * Complex.exp (2 * Real.pi * Complex.I / 7) ^ ((row i).val * j.val) := by
  have h₁ : e 1 = Complex.exp (2 * Real.pi * Complex.I / 7) := by
    simpa using ZMod.stdAddChar_coe (N := 7) (1 : ℤ)
  rw [← h₁, ← AddChar.map_nsmul_eq_pow]
  change scale * e _ = scale * e _
  congr 2
  simp [nsmul_eq_mul]
  exact congrArg (row i * ·) (ZMod.natCast_zmod_val (show K from j)).symm

theorem conj_e (t : K) : conj (e t) = e (-t) := by
  change conj (ZMod.toCircle t : ℂ) = (ZMod.toCircle (-t) : ℂ)
  rw [← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

theorem scale_prod : scale * star scale = 1 / 7 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  have hc : (Real.sqrt 7 : ℂ)^2 = 7 := by exact_mod_cast h
  simp only [scale, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← sq, hc, one_div]

theorem row_orthogonality (i j : Fin 3) :
    (D * Dᴴ) i j = if i = j then 7 else 0 := by
  have inj : Function.Injective row := by decide +kernel
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, D, Complex.star_def,
    conj_e, ← AddChar.map_add_eq_mul]
  have h := AddChar.sum_mulShift (row i - row j) (ZMod.isPrimitive_stdAddChar 7)
  convert! h using 1
  · apply Finset.sum_congr rfl
    intro k _
    congr 1
    change row i * (show K from k) + -(row j * (show K from k)) = (show K from k) * _
    ring
  · simp [sub_eq_zero, inj.eq_iff, ZMod.card]

theorem parseval : F * Fᴴ = 1 := by
  ext i j
  rw [F, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
  simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, scale_prod, row_orthogonality]
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

end Frames37
