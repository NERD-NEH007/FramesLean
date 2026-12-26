import FrameDeletion.Proof

/-! The eight theorems of `FrameDeletion.Statement`, restated word for word and proved. Each `example` at the end ties a
released theorem to its pinned version. -/
namespace FrameDeletion.Release
open Matrix

variable {k n : ℕ}

/-- Double count: each minor of `F` is a minor of exactly `n + 1 - k` deletions. -/
theorem sum_total_delete (F : Matrix (Fin k) (Fin (n + 1)) ℝ) :
    ∑ i, total (delete F i) = ((n : ℝ) + 1 - k) * total F :=
  FrameDeletionProof.double_count F

theorem least_le_least_delete (hk : k ≤ n) (F : Matrix (Fin k) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    least F ≤ least (delete F i) :=
  FrameDeletionProof.least_mono hk F i

theorem share_pos (hk : k ≤ n + 1) (F : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hF : ∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0) :
    0 < share F :=
  FrameDeletionProof.positive_share hk hF

/-- **Deletion rule with bounds.** -/
theorem inv_share_ge_of_le (hk : k ≤ n) (F : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hF : ∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0)
    (v : Fin (n + 1) → ℝ) (hle : ∀ i, share (delete F i) ≤ v i) :
    (∑ i, 1 / v i) / ((n : ℝ) + 1 - k) ≤ 1 / share F :=
  FrameDeletionProof.rule_of_le hk hF v hle

/-- **Per-deletion rule.** -/
theorem inv_share_ge (hk : k ≤ n) (F : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hF : ∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0) :
    (∑ i, 1 / share (delete F i)) / ((n : ℝ) + 1 - k) ≤ 1 / share F :=
  FrameDeletionProof.rule_of_le hk hF _ fun _ => le_rfl

/-- Three rows, as in the source: the factor is `1 / (n - 2)`. -/
theorem inv_share_ge_three (hn : 3 ≤ n) (F : Matrix (Fin 3) (Fin (n + 1)) ℝ)
    (hF : ∀ c : Fin 3 ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0) :
    (∑ i, 1 / share (delete F i)) / ((n : ℝ) - 2) ≤ 1 / share F :=
  FrameDeletionProof.rule_three hn hF

/-- Equal bounds. -/
theorem share_le_of_le (hk : k ≤ n) (F : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hF : ∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0)
    (v : ℝ) (hle : ∀ i, share (delete F i) ≤ v) :
    share F ≤ ((n : ℝ) + 1 - k) / ((n : ℝ) + 1) * v :=
  FrameDeletionProof.equal_bounds hk hF v hle

/-- Some deletion raises the least share by the factor `(n + 1) / (n + 1 - k)` at least. -/
theorem exists_delete_share_ge (hk : k ≤ n) (F : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hF : ∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0) :
    ∃ i, ((n : ℝ) + 1) / ((n : ℝ) + 1 - k) * share F ≤ share (delete F i) :=
  FrameDeletionProof.exists_ge hk hF

example : type_of% @FrameDeletion.Release.sum_total_delete = type_of% @FrameDeletion.sum_total_delete := rfl
example : type_of% @FrameDeletion.Release.least_le_least_delete = type_of% @FrameDeletion.least_le_least_delete := rfl
example : type_of% @FrameDeletion.Release.share_pos = type_of% @FrameDeletion.share_pos := rfl
example : type_of% @FrameDeletion.Release.inv_share_ge_of_le = type_of% @FrameDeletion.inv_share_ge_of_le := rfl
example : type_of% @FrameDeletion.Release.inv_share_ge = type_of% @FrameDeletion.inv_share_ge := rfl
example : type_of% @FrameDeletion.Release.inv_share_ge_three = type_of% @FrameDeletion.inv_share_ge_three := rfl
example : type_of% @FrameDeletion.Release.share_le_of_le = type_of% @FrameDeletion.share_le_of_le := rfl
example : type_of% @FrameDeletion.Release.exists_delete_share_ge = type_of% @FrameDeletion.exists_delete_share_ge := rfl

end FrameDeletion.Release
