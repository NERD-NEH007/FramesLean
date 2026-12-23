import BalanceRankThree.Release

/-!
Which hypotheses of the three general theorems are needed. `hF` in `gl_invariant` is not: when `det (F Fᴴ) = 0`, both
`(F Fᴴ)⁻¹` and `(G F (G F)ᴴ)⁻¹` are Lean's `0`, both least shares are divisions by `0`, and the identities still hold.
The other hypotheses are needed.
-/
namespace BalanceRankThree.Hypotheses
open Matrix

variable {r n : ℕ}

/-- `gl_invariant` without `hF`. -/
theorem gl_invariant_without_hF (F : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin r) (Fin r) ℝ) (hG : G.det ≠ 0) :
    leastShare (G * F) = leastShare F ∧ (∀ c, minor (G * F) c = least (G * F) ↔ minor F c = least F) ∧
      ∀ w, GBalanced (G * F) w ↔ GBalanced F w :=
  BalanceRankThree.Pf.invariant_of_det_ne_zero F G hG

/-- `hF` in `exists_parseval_normalization` is needed, for every `F`. -/
theorem normalization_iff (F : Matrix (Fin r) (Fin n) ℝ) :
    (∃ G : Matrix (Fin r) (Fin r) ℝ, G.det ≠ 0 ∧ G * F ∈ parseval ℝ r n) ↔ (F * Fᴴ).det ≠ 0 := by
  refine ⟨?_, BalanceRankThree.Release.exists_parseval_normalization F⟩
  rintro ⟨G, -, h⟩ h0
  have h1 : G * F * (G * F)ᴴ = 1 := h
  have h2 := BalanceRankThree.Pf.det_gram_mul F G
  rw [h1, h0, Matrix.det_one, mul_zero] at h2
  exact one_ne_zero h2

/-- `hF` in `parseval_reduction` is needed: it fails for `hexFrame`, whose least minor is `1` and least share `1/72`. -/
theorem not_parseval_reduction_hex : leastShare hexFrame ≠ least hexFrame := by
  rw [BalanceRankThree.Release.hex_leastShare, BalanceRankThree.Pf.least_hex]; norm_num

end BalanceRankThree.Hypotheses
