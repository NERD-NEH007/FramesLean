import BalanceRankThree.Statement
import Mathlib.Data.Real.Pointwise
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
Invariance under `F ↦ G F`, the Parseval case, and the Parseval normalization. Only the pinned definitions and the pinned
`Fintype` instance are used; none of the pinned theorems.
-/
namespace BalanceRankThree.Pf
open Matrix

variable {r n : ℕ}

theorem submatrix_mul_left (F : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin r) (Fin r) ℝ) (c : Fin r ↪o Fin n) :
    (G * F).submatrix id c = G * F.submatrix id c := by
  ext i j; simp [Matrix.mul_apply]

theorem minor_mul (F : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin r) (Fin r) ℝ) (c : Fin r ↪o Fin n) :
    minor (G * F) c = G.det ^ 2 * minor F c := by
  simp only [minor, submatrix_mul_left, Matrix.det_mul, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem least_mul (F : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin r) (Fin r) ℝ) :
    least (G * F) = G.det ^ 2 * least F := by
  simp only [least, minor_mul]
  exact (Real.mul_iInf_of_nonneg (sq_nonneg _) _).symm

theorem gram_mul (F : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin r) (Fin r) ℝ) :
    G * F * (G * F)ᴴ = G * (F * Fᴴ) * Gᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem det_conjTranspose_real (G : Matrix (Fin r) (Fin r) ℝ) : (Gᴴ).det = G.det := by
  rw [Matrix.det_conjTranspose, star_trivial]

theorem det_gram_mul (F : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin r) (Fin r) ℝ) :
    (G * F * (G * F)ᴴ).det = G.det ^ 2 * (F * Fᴴ).det := by
  rw [gram_mul, Matrix.det_mul, Matrix.det_mul, det_conjTranspose_real]; ring

theorem leastShare_mul (F : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin r) (Fin r) ℝ) (hG : G.det ≠ 0) :
    leastShare (G * F) = leastShare F := by
  rw [leastShare, leastShare, least_mul, det_gram_mul, mul_div_mul_left _ _ (pow_ne_zero 2 hG)]

theorem ties_mul (F : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin r) (Fin r) ℝ) (hG : G.det ≠ 0) (c : Fin r ↪o Fin n) :
    minor (G * F) c = least (G * F) ↔ minor F c = least F := by
  rw [minor_mul, least_mul]
  exact mul_right_inj' (pow_ne_zero 2 hG)

/-- `(G F_T)⁻¹ G F = F_T⁻¹ F`, also when `F_T` is singular (both inverses are then `0`). -/
theorem oblique_mul (F : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin r) (Fin r) ℝ) (hG : G.det ≠ 0) (c : Fin r ↪o Fin n) :
    oblique (G * F) c = oblique F c := by
  have h : G⁻¹ * (G * F) = F := Matrix.nonsing_inv_mul_cancel_left G F (isUnit_iff_ne_zero.2 hG)
  rw [oblique, oblique, submatrix_mul_left, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc, h,
    ← Matrix.mul_assoc]

theorem average_mul (F : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin r) (Fin r) ℝ) (hG : G.det ≠ 0)
    (w : (Fin r ↪o Fin n) → ℝ) : average (G * F) w = average F w := by
  simp only [average, oblique_mul F G hG]

theorem proj_mul (F : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin r) (Fin r) ℝ) (hG : G.det ≠ 0) :
    proj (G * F) = proj F := by
  have h1 : G⁻¹ * (G * F) = F := Matrix.nonsing_inv_mul_cancel_left G F (isUnit_iff_ne_zero.2 hG)
  have h2 : Gᴴ * (Gᴴ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (by rwa [det_conjTranspose_real]))
  calc proj (G * F) = Fᴴ * (Gᴴ * (Gᴴ)⁻¹) * (F * Fᴴ)⁻¹ * (G⁻¹ * (G * F)) := by
        rw [proj, gram_mul, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = proj F := by rw [h1, h2, Matrix.mul_one, proj]

theorem isTieWeight_mul (F : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin r) (Fin r) ℝ) (hG : G.det ≠ 0)
    (w : (Fin r ↪o Fin n) → ℝ) : IsTieWeight (G * F) w ↔ IsTieWeight F w := by
  simp only [IsTieWeight, ties_mul F G hG]

/-- Invariance, with no hypothesis on `F Fᴴ`. -/
theorem invariant_of_det_ne_zero (F : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin r) (Fin r) ℝ) (hG : G.det ≠ 0) :
    leastShare (G * F) = leastShare F ∧ (∀ c, minor (G * F) c = least (G * F) ↔ minor F c = least F) ∧
      ∀ w, GBalanced (G * F) w ↔ GBalanced F w :=
  ⟨leastShare_mul F G hG, ties_mul F G hG, fun w => by
    rw [GBalanced, GBalanced, isTieWeight_mul F G hG, average_mul F G hG, proj_mul F G hG]⟩

theorem parseval_case (F : Matrix (Fin r) (Fin n) ℝ) (hF : F * Fᴴ = 1) :
    leastShare F = least F ∧ ∀ w, GBalanced F w ↔ Balanced F w := by
  refine ⟨by rw [leastShare, hF, Matrix.det_one, div_one], fun w => ?_⟩
  rw [GBalanced, Balanced, proj, hF, inv_one, Matrix.mul_one]

/-! ### Normalization: an orthogonal basis for `(x, y) ↦ (x F) ⬝ (y F)`, rescaled -/

/-- The form `(x, y) ↦ (x F) ⬝ (y F)` on row vectors. -/
noncomputable def rowForm (F : Matrix (Fin r) (Fin n) ℝ) : LinearMap.BilinForm ℝ (Fin r → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => (x ᵥ* F) ⬝ᵥ (y ᵥ* F))
    (fun a b c => by simp only [Matrix.add_vecMul, add_dotProduct])
    (fun a b c => by simp only [Matrix.smul_vecMul, smul_dotProduct])
    (fun a b c => by simp only [Matrix.add_vecMul, dotProduct_add])
    (fun a b c => by simp only [Matrix.smul_vecMul, dotProduct_smul])

theorem rowForm_apply (F : Matrix (Fin r) (Fin n) ℝ) (x y : Fin r → ℝ) :
    rowForm F x y = (x ᵥ* F) ⬝ᵥ (y ᵥ* F) := rfl

theorem rowForm_self_pos (F : Matrix (Fin r) (Fin n) ℝ) (hF : (F * Fᴴ).det ≠ 0) (x : Fin r → ℝ) (hx : x ≠ 0) :
    0 < rowForm F x x := by
  rw [rowForm_apply]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => hx ?_
  have h0 : x ᵥ* F = 0 := funext fun i => mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h.symm i (Finset.mem_univ i))
  calc x = x ᵥ* (F * Fᴴ * (F * Fᴴ)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hF), Matrix.vecMul_one]
    _ = 0 := by rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, h0, Matrix.zero_vecMul, Matrix.zero_vecMul]

theorem exists_normalization (F : Matrix (Fin r) (Fin n) ℝ) (hF : (F * Fᴴ).det ≠ 0) :
    ∃ G : Matrix (Fin r) (Fin r) ℝ, G.det ≠ 0 ∧ G * F * (G * F)ᴴ = 1 := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := rowForm F)
    ⟨fun x y => by simp only [rowForm_apply, RingHom.id_apply]; exact dotProduct_comm _ _⟩
  let b := v.reindex (finCongr (Module.finrank_fin_fun ℝ (n := r)))
  have hb : ∀ i j, i ≠ j → rowForm F (b i) (b j) = 0 := fun i j hij => by
    simp only [b, Module.Basis.reindex_apply]
    exact hv ((Equiv.injective _).ne hij)
  have hp : ∀ i, 0 < rowForm F (b i) (b i) := fun i => rowForm_self_pos F hF _ (b.ne_zero i)
  let G : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i => (Real.sqrt (rowForm F (b i) (b i)))⁻¹ • b i
  have hrow : ∀ i, (G * F) i = (Real.sqrt (rowForm F (b i) (b i)))⁻¹ • (b i ᵥ* F) := fun i => by
    rw [← Matrix.smul_vecMul]; rfl
  have h1 : G * F * (G * F)ᴴ = 1 := by
    ext i j
    have h : (G * F * (G * F)ᴴ) i j = (G * F) i ⬝ᵥ (G * F) j := by
      simp only [Matrix.mul_apply (M := G * F), Matrix.conjTranspose_apply, star_trivial, dotProduct]
    rw [h, hrow, hrow, smul_dotProduct, dotProduct_smul, ← rowForm_apply, smul_eq_mul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hp i).le, inv_mul_cancel₀ (hp i).ne']
    · rw [hb i j hij, Matrix.one_apply_ne hij, mul_zero, mul_zero]
  refine ⟨G, fun h => ?_, h1⟩
  have h2 := det_gram_mul F G
  rw [h1, h, Matrix.det_one] at h2
  norm_num at h2

end BalanceRankThree.Pf
