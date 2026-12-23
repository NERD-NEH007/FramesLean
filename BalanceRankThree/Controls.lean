import BalanceRankThree.Release

/-!
Checks that must be able to fail: each altered claim is proved false. Last, the hypotheses of `gl_invariant` are shown
satisfiable.
-/
namespace BalanceRankThree.Controls
open Matrix

/-- `leastShare hexFrame = 1 / 73` is false. -/
theorem not_hex_leastShare_73 : ¬ leastShare hexFrame = 1 / 73 := by
  rw [BalanceRankThree.Release.hex_leastShare]; norm_num

/-- `hex_ties` with `{0, 2, 4}` added to `consec` is false. -/
theorem not_hex_ties_larger :
    ¬ ∀ c : Fin 3 ↪o Fin 6, minor hexFrame c = least hexFrame ↔ cols c ∈ insert {0, 2, 4} consec := by
  intro h
  have hc : cols (BalanceRankThree.Pf.emb 0 2 4 (by decide)) = {0, 2, 4} := BalanceRankThree.Pf.cols_eq _
  have h1 := (h (BalanceRankThree.Pf.emb 0 2 4 (by decide))).2 (by rw [hc]; exact Finset.mem_insert_self _ _)
  rw [BalanceRankThree.Release.hex_ties, hc] at h1
  exact absurd h1 (by decide)

/-- Weight `1/3` on `{0,1,2}, {2,3,4}, {0,4,5}`, and `0` elsewhere. -/
noncomputable def altWeight (c : Fin 3 ↪o Fin 6) : ℝ :=
  if cols c ∈ ({{0, 1, 2}, {2, 3, 4}, {0, 4, 5}} : Finset (Finset (Fin 6))) then 1 / 3 else 0

/-- The alternating weight does not balance `hexFrame`. -/
theorem not_balanced_altWeight : ¬ GBalanced hexFrame altWeight := by
  intro h
  have h1 := congrFun (BalanceRankThree.Release.hex_weight_unique _ h) (BalanceRankThree.Pf.tie 1)
  have hc : cols (BalanceRankThree.Pf.tie 1) = {1, 2, 3} := BalanceRankThree.Pf.cols_eq _
  rw [BalanceRankThree.Pf.hexWeight_tie, altWeight, hc, if_neg (by decide)] at h1
  norm_num at h1

/-- It is a tie weight, so what fails is the average itself. -/
theorem altWeight_isTieWeight : IsTieWeight hexFrame altWeight := by
  have h0 : ∀ c, cols c ∉ consec → altWeight c = 0 := fun c hc =>
    if_neg fun h => hc ((by decide : ({{0, 1, 2}, {2, 3, 4}, {0, 4, 5}} : Finset (Finset (Fin 6))) ⊆ consec) h)
  refine ⟨fun c => ?_, ?_, fun c hc => ?_⟩
  · rw [altWeight]; split_ifs <;> norm_num
  · have h : ∀ k, altWeight (BalanceRankThree.Pf.tie k) = ![1 / 3, 0, 1 / 3, 0, 1 / 3, 0] k := by
      intro k
      have hk : cols (BalanceRankThree.Pf.tie k) =
          {BalanceRankThree.Pf.T k 0, BalanceRankThree.Pf.T k 1, BalanceRankThree.Pf.T k 2} := by
        rw [BalanceRankThree.Pf.cols_eq, BalanceRankThree.Pf.tie_apply, BalanceRankThree.Pf.tie_apply,
          BalanceRankThree.Pf.tie_apply]
      rw [altWeight, hk]
      fin_cases k
      exacts [if_pos (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide), if_pos (by decide),
        if_neg (by decide)]
    rw [BalanceRankThree.Pf.sum_ties _ h0, Fin.sum_univ_six]
    simp only [h]
    have hs : (1 / 3 + 0 + 1 / 3 + 0 + 1 / 3 + 0 : ℝ) = 1 := by norm_num
    exact hs
  · exact (BalanceRankThree.Release.hex_ties c).2 (by_contra fun h => hc (h0 c h))

theorem altWeight_average_ne : average hexFrame altWeight ≠ proj hexFrame := fun h =>
  not_balanced_altWeight ⟨altWeight_isTieWeight, h⟩

/-- `leastShare intFrame = 149769 / 5639751` is false. -/
theorem not_int_leastShare_off_by_one : ¬ leastShare intFrame = 149769 / 5639751 := by
  rw [BalanceRankThree.Release.int_leastShare]; norm_num

theorem hex_gram_det_ne_zero : (hexFrame * hexFrameᴴ).det ≠ 0 := by
  rw [BalanceRankThree.Pf.det_gram_hex]; norm_num

/-- With `G = 0` the least share of `hexFrame` changes. -/
theorem leastShare_zero_mul : leastShare ((0 : Matrix (Fin 3) (Fin 3) ℝ) * hexFrame) ≠ leastShare hexFrame := by
  rw [BalanceRankThree.Release.hex_leastShare, leastShare, BalanceRankThree.Pf.least_mul, Matrix.det_zero]
  norm_num

/-- `gl_invariant` without `hG` is false: `G = 0`, `F = hexFrame`. -/
theorem not_gl_invariant_without_hG :
    ¬ ∀ (r n : ℕ) (F : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin r) (Fin r) ℝ) (_ : (F * Fᴴ).det ≠ 0),
      leastShare (G * F) = leastShare F ∧ (∀ c, minor (G * F) c = least (G * F) ↔ minor F c = least F) ∧
        ∀ w, GBalanced (G * F) w ↔ GBalanced F w :=
  fun h => leastShare_zero_mul (h 3 6 hexFrame 0 hex_gram_det_ne_zero).1

/-- The hypotheses of `gl_invariant` are satisfiable: `F = hexFrame`, `G = 1`. -/
theorem gl_invariant_hypotheses :
    (1 : Matrix (Fin 3) (Fin 3) ℝ).det ≠ 0 ∧ (hexFrame * hexFrameᴴ).det ≠ 0 :=
  ⟨by rw [Matrix.det_one]; exact one_ne_zero, hex_gram_det_ne_zero⟩

end BalanceRankThree.Controls
