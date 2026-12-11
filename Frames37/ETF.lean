module
public import Frames37.Gram

/-!
The normalized Gram matrix has constant diagonal and constant off-diagonal squared modulus.
-/

public section
namespace Frames37
open Matrix
open scoped ComplexConjugate

private theorem normalized_gram (x y : Fin 7) : (Fᴴ * F) x y = (1/7 : ℂ) * (Dᴴ * D) x y := by
  simp only [F, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
    smul_eq_mul, ← mul_assoc, scale_prod]

theorem equal_norm (x : Fin 7) : (Fᴴ * F) x x = 3/7 := by
  rw [normalized_gram, gram_diag]
  norm_num

theorem equiangular {x y : Fin 7} (h : x ≠ y) : Complex.normSq ((Fᴴ * F) x y) = 2/49 := by
  have hg : star ((Dᴴ * D) x y) = (Dᴴ * D) y x := by
    change (Dᴴ * D)ᴴ y x = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj, normalized_gram, map_mul]
  change (1/7 : ℂ) * (Dᴴ * D) x y * (conj (1/7) * star ((Dᴴ * D) x y)) = _
  rw [hg, gram_edge h, gram_reverse h, show conj (1/7 : ℂ) = 1/7 by rw [map_div₀, map_one, map_ofNat]]
  cases res (y-x) <;> simp [pick] <;> linear_combination period_prod / 49

end Frames37
