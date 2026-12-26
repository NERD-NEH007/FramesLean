import FrameDeletion.Proof

/-! Hypotheses of the pinned theorems that are not needed, each with a proof without it. The pinned statements are not changed. -/
namespace FrameDeletion.Hypotheses
open FrameDeletion (minorSq total least share delete)

variable {k n N : ℕ}

theorem least_nonneg (F : Matrix (Fin k) (Fin N) ℝ) : 0 ≤ least F := Real.iInf_nonneg (FrameDeletionProof.minorSq_nonneg F)

theorem share_nonneg (F : Matrix (Fin k) (Fin N) ℝ) : 0 ≤ share F :=
  div_nonneg (least_nonneg F) (Finset.sum_nonneg fun c _ => FrameDeletionProof.minorSq_nonneg F c)

/-- With fewer than `k` columns there is no minor, and the least minor is the default value `0`. -/
theorem least_eq_zero_of_lt (h : N < k) (F : Matrix (Fin k) (Fin N) ℝ) : least F = 0 := by
  have : IsEmpty (Fin k ↪o Fin N) := ⟨fun c => absurd (FrameDeletionProof.emb_le c) (not_le.2 h)⟩
  exact Real.iInf_of_isEmpty _

/-- A vanishing minor makes the least share `0`. -/
theorem share_eq_zero {F : Matrix (Fin k) (Fin N) ℝ} (hF : ¬ ∀ c : Fin k ↪o Fin N, (F.submatrix id c).det ≠ 0) : share F = 0 := by
  push Not at hF
  obtain ⟨c, hc⟩ := hF
  have h : minorSq F c = 0 := by rw [minorSq, hc]; norm_num
  rw [share, le_antisymm (h ▸ FrameDeletionProof.least_le F c) (least_nonneg F), zero_div]

/-- `inv_share_ge_of_le` without `k ≤ n`. -/
theorem inv_share_ge_of_le_all (F : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hF : ∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0)
    (v : Fin (n + 1) → ℝ) (hle : ∀ i, share (delete F i) ≤ v i) :
    (∑ i, 1 / v i) / ((n : ℝ) + 1 - k) ≤ 1 / share F := by
  by_cases hk : k ≤ n
  · exact FrameDeletionProof.rule_of_le hk hF v hle
  · have h : ((n + 1 : ℕ) : ℝ) ≤ k := Nat.cast_le.2 (by omega)
    push_cast at h
    exact (div_nonpos_of_nonneg_of_nonpos
      (Finset.sum_nonneg fun i _ => one_div_nonneg.2 ((share_nonneg _).trans (hle i))) (by linarith)).trans
      (one_div_nonneg.2 (share_nonneg F))

/-- `inv_share_ge` without `k ≤ n`. -/
theorem inv_share_ge_all (F : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hF : ∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0) :
    (∑ i, 1 / share (delete F i)) / ((n : ℝ) + 1 - k) ≤ 1 / share F := inv_share_ge_of_le_all F hF _ fun _ => le_rfl

/-- `inv_share_ge_three` without `3 ≤ n`. -/
theorem inv_share_ge_three_all (F : Matrix (Fin 3) (Fin (n + 1)) ℝ)
    (hF : ∀ c : Fin 3 ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0) :
    (∑ i, 1 / share (delete F i)) / ((n : ℝ) - 2) ≤ 1 / share F := by
  have h := inv_share_ge_all F hF
  rwa [show (n : ℝ) + 1 - ((3 : ℕ) : ℝ) = n - 2 by push_cast; ring] at h

/-- `share_le_of_le` without the condition on the minors. -/
theorem share_le_of_le_all (hk : k ≤ n) (F : Matrix (Fin k) (Fin (n + 1)) ℝ) (v : ℝ) (hle : ∀ i, share (delete F i) ≤ v) :
    share F ≤ ((n : ℝ) + 1 - k) / ((n : ℝ) + 1) * v := by
  by_cases hF : ∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0
  · exact FrameDeletionProof.equal_bounds hk hF v hle
  · rw [share_eq_zero hF]
    exact mul_nonneg (div_nonneg (FrameDeletionProof.factor_pos hk).le (by positivity)) ((share_nonneg _).trans (hle 0))

/-- `exists_delete_share_ge` with no hypothesis at all. -/
theorem exists_delete_share_ge_all (F : Matrix (Fin k) (Fin (n + 1)) ℝ) :
    ∃ i, ((n : ℝ) + 1) / ((n : ℝ) + 1 - k) * share F ≤ share (delete F i) := by
  by_cases hk : k ≤ n
  · by_cases hF : ∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0
    · exact FrameDeletionProof.exists_ge hk hF
    · exact ⟨0, by rw [share_eq_zero hF, mul_zero]; exact share_nonneg _⟩
  · have h : ((n + 1 : ℕ) : ℝ) ≤ k := Nat.cast_le.2 (by omega)
    push_cast at h
    exact ⟨0, (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
      (share_nonneg F)).trans (share_nonneg _)⟩

/-- `least_le_least_delete` fails only at `k = n + 1`: for `k > n + 1` both sides are `0`. -/
theorem least_le_least_delete_of_ne (hk : k ≠ n + 1) (F : Matrix (Fin k) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    least F ≤ least (delete F i) := by
  by_cases h : k ≤ n
  · exact FrameDeletionProof.least_mono h F i
  · rw [least_eq_zero_of_lt (by omega) F]
    exact least_nonneg _

end FrameDeletion.Hypotheses
