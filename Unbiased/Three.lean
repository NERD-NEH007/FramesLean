import Unbiased.Minor
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace Unbiased
open Matrix
/-- The four minor sizes of a unitary order-three Hadamard give 1, 1/3, 1/3 and 1. -/
theorem dimension_three (H : Matrix (Fin 3) (Fin 3) ℂ) (hu : H*Hᴴ=1)
    (hf : ∀ i j,Complex.normSq (H i j)=1/3) :
    Complex.normSq H.det=1 ∧ (∀ i j,Complex.normSq (H i j)=1/3) ∧
    ∀ i j : Fin 3, Complex.normSq (H.submatrix i.succAbove j.succAbove).det=1/3 := by
  have h := congrArg det hu
  rw [det_mul,det_conjTranspose,Complex.star_def,Complex.mul_conj,det_one] at h
  have hd : Complex.normSq H.det=1 := by exact_mod_cast h
  have ha : H.adjugate=H.det • Hᴴ := by
    calc H.adjugate=H.adjugate*(H*Hᴴ) := by rw [hu,Matrix.mul_one]
         _ = _ := by rw [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
  refine ⟨hd,hf,fun i j => ?_⟩
  have h1 := congrArg Complex.normSq (adjugate_fin_succ_eq_det_submatrix H j i)
  rw [ha,Matrix.smul_apply,smul_eq_mul,Complex.normSq_mul,hd,one_mul,Matrix.conjTranspose_apply,
    Complex.star_def,Complex.normSq_conj,hf,Complex.normSq_mul,map_pow] at h1
  simpa using h1.symm
end Unbiased
