import Paley.Distribution
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.NoncommRing

namespace Paley
open Matrix
noncomputable section
private def S : Matrix (Fin 8) (Fin 8) ℂ := fun i j => (sign i j : ℂ)

private theorem ss : S*S=(-7:ℂ) • 1 := by
  ext i j
  have h := conference i j
  have hh : ∑ k, S i k * S j k = (if i=j then (7:ℂ) else 0) := by
    unfold S
    by_cases he : i=j
    · subst j; simp at h ⊢; exact_mod_cast h
    · rw [if_neg he] at h ⊢; exact_mod_cast h
  change (∑ k, S i k * S k j) = _
  have sk (k) : S k j = -S j k := by simp [S,sign_skew j k]
  simp only [sk,mul_neg,Finset.sum_neg_distrib,hh,Matrix.smul_apply,smul_eq_mul,one_apply]
  split <;> norm_num

private theorem gram_repr : gram = (1/2:ℂ) • (1+z • S) := by
  ext i j
  simp [gram,Matrix.one_apply,S]

theorem hermitian : gram.IsHermitian := by
  ext i j
  have hz : star z = -z := by simp [z,neg_div]
  have hs (a b) : star (S a b) = S a b := by simp [S]
  rw [gram_repr]
  simp only [Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply,
    smul_eq_mul,star_mul',star_add,star_div₀,star_one,star_ofNat,hz,hs]
  rw [show S j i = -S i j by simp [S,sign_skew i j]]
  by_cases h : i=j <;> simp [h,eq_comm]

theorem idempotent : gram*gram=gram := by
  have h7 : (Real.sqrt 7:ℂ)^2=7 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤7)
  have hz : z*z=(-1/7:ℂ) := by rw [← sq,z,div_pow,h7,Complex.I_sq]
  rw [gram_repr,Matrix.smul_mul,Matrix.mul_smul,add_mul,one_mul,mul_add,mul_one,
    Matrix.smul_mul,Matrix.mul_smul,ss]
  simp only [smul_smul,← mul_assoc,hz]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

theorem gram_trace : gram.trace=4 := by
  simp [Matrix.trace, Matrix.diag,gram,sign]
  norm_num
end
end Paley
