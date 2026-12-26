import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Data.Real.Archimedean

namespace FrameDeletion
open Matrix

noncomputable instance (k N : ℕ) : Fintype (Fin k ↪o Fin N) := Fintype.ofFinite _

variable {k n : ℕ}

/-- The squared minor on the columns `c`. -/
noncomputable def minorSq {N : ℕ} (F : Matrix (Fin k) (Fin N) ℝ) (c : Fin k ↪o Fin N) : ℝ :=
  (F.submatrix id c).det ^ 2

/-- The sum of the squared maximal minors. -/
noncomputable def total {N : ℕ} (F : Matrix (Fin k) (Fin N) ℝ) : ℝ := ∑ c, minorSq F c

/-- The least squared maximal minor. -/
noncomputable def least {N : ℕ} (F : Matrix (Fin k) (Fin N) ℝ) : ℝ := ⨅ c, minorSq F c

/-- The least share. -/
noncomputable def share {N : ℕ} (F : Matrix (Fin k) (Fin N) ℝ) : ℝ := least F / total F

/-- `F` with column `i` deleted. -/
def delete (F : Matrix (Fin k) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) : Matrix (Fin k) (Fin n) ℝ :=
  F.submatrix id i.succAbove

/-- Double count: each minor of `F` is a minor of exactly `n + 1 - k` deletions. -/
theorem sum_total_delete (F : Matrix (Fin k) (Fin (n + 1)) ℝ) :
    ∑ i, total (delete F i) = ((n : ℝ) + 1 - k) * total F := by sorry

theorem least_le_least_delete (hk : k ≤ n) (F : Matrix (Fin k) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    least F ≤ least (delete F i) := by sorry

theorem share_pos (hk : k ≤ n + 1) (F : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hF : ∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0) :
    0 < share F := by sorry

/-- **Deletion rule with bounds.** -/
theorem inv_share_ge_of_le (hk : k ≤ n) (F : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hF : ∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0)
    (v : Fin (n + 1) → ℝ) (hle : ∀ i, share (delete F i) ≤ v i) :
    (∑ i, 1 / v i) / ((n : ℝ) + 1 - k) ≤ 1 / share F := by sorry

/-- **Per-deletion rule.** -/
theorem inv_share_ge (hk : k ≤ n) (F : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hF : ∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0) :
    (∑ i, 1 / share (delete F i)) / ((n : ℝ) + 1 - k) ≤ 1 / share F := by sorry

/-- Three rows, as in the source: the factor is `1 / (n - 2)`. -/
theorem inv_share_ge_three (hn : 3 ≤ n) (F : Matrix (Fin 3) (Fin (n + 1)) ℝ)
    (hF : ∀ c : Fin 3 ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0) :
    (∑ i, 1 / share (delete F i)) / ((n : ℝ) - 2) ≤ 1 / share F := by sorry

/-- Equal bounds. -/
theorem share_le_of_le (hk : k ≤ n) (F : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hF : ∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0)
    (v : ℝ) (hle : ∀ i, share (delete F i) ≤ v) :
    share F ≤ ((n : ℝ) + 1 - k) / ((n : ℝ) + 1) * v := by sorry

/-- Some deletion raises the least share by the factor `(n + 1) / (n + 1 - k)` at least. -/
theorem exists_delete_share_ge (hk : k ≤ n) (F : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hF : ∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0) :
    ∃ i, ((n : ℝ) + 1) / ((n : ℝ) + 1 - k) * share F ≤ share (delete F i) := by sorry

end FrameDeletion
