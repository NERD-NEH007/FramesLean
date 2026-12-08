/-
FramesTau.StatementChecks (proved, no sorry): the inline sum in `tau_bound` / `F0_tau` is the quadratic form of
A_I = F_I F_I* (Mathlib matrices), so the statement says lambda_min(A_I) <= tau* for some I.
-/
import FramesTau.Statement

namespace FramesTau

open Frames36 Matrix

/-- `∑_{j ∈ I} |f_j* ψ|² = ψ* (F_I F_I*) ψ` for the three columns `a, b, c`. -/
theorem qf_eq (F : Matrix (Fin 3) (Fin 6) ℂ) (a b c : Fin 6) (ψ : Fin 3 → ℂ) :
    (((Complex.normSq (∑ r, star (F r a) * ψ r) + Complex.normSq (∑ r, star (F r b) * ψ r)
        + Complex.normSq (∑ r, star (F r c) * ψ r) : ℝ)) : ℂ) =
      star ψ ⬝ᵥ ((F.submatrix id ![a, b, c] * (F.submatrix id ![a, b, c])ᴴ) *ᵥ ψ) := by
  simp only [Complex.ofReal_add, ← Complex.mul_conj, dotProduct, mulVec, mul_apply, conjTranspose_apply,
    submatrix_apply, id, Fin.sum_univ_three, Pi.star_apply, map_add, map_mul, Complex.star_def,
    Complex.conj_conj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one]
  ring

end FramesTau
