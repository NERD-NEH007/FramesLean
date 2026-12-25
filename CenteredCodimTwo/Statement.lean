import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Bounds.Basic

/-!
Centered real Parseval frames with two more columns than rows.

A real `r × n` Parseval frame `F` (`F * Fᴴ = 1`) is *centered* when its columns sum to zero. For `n = r + 2` the row
space of `F` is the orthogonal complement of the all-ones vector and one more unit vector `t` whose entries sum to
zero (`IsSpacing F t`, `exists_spacing`), and the squared maximal minor on the columns other than `i` and `j` is
`(t j - t i)² / n` (`minor_eq`). So a frame with a large least minor is a list of `n` well separated points on a line.
The largest least squared minor is

  `12 / (n² (n² - 1))`

(`isGreatest_value`), and it is reached exactly when the entries of `t` are equally spaced (`least_eq_value_iff`); the
optimal frame is unique up to an orthogonal `r × r` matrix on the left and the order of the columns
(`optimum_unique`). If the sorted entries of `t` have least gap `h` and some gap `R * h`, the least squared minor is at
most `gapBound r k R`, with equality exactly when all other gaps equal `h` (`least_le_gapBound`, `gapBound_eq_iff`,
`gapBound_attained`).

Conventions. The number of columns is written `r + 2` and appears in the formulas as `(r : ℝ) + 2`. Column sets are
order embeddings `Fin r ↪o Fin (r + 2)`. The definitions `minor`, `least` and `parseval` and the `Fintype` instance are
verbatim copies of those used for the balance law.

What this file does NOT contain: complex frames; frames with more than `r + 2` columns; the largest least minor of
Parseval frames that are not centered; signings; any reading of the columns as a point configuration.
-/
namespace CenteredCodimTwo
open Matrix

/-! ### Verbatim copies of the balance-law definitions -/

variable {𝕂 : Type*} [RCLike 𝕂] {r n : ℕ}

noncomputable instance : Fintype (Fin r ↪o Fin n) := Fintype.ofFinite _

/-- Squared absolute minor on the columns `c`. -/
noncomputable def minor (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) : ℝ :=
  ‖(F.submatrix id c).det‖ ^ 2

/-- The least squared minor. -/
noncomputable def least (F : Matrix (Fin r) (Fin n) 𝕂) : ℝ := ⨅ c : Fin r ↪o Fin n, minor F c

/-- Parseval frames. -/
def parseval (𝕂 : Type*) [RCLike 𝕂] (r n : ℕ) : Set (Matrix (Fin r) (Fin n) 𝕂) := {F | F * Fᴴ = 1}

/-! ### Centered frames with `r + 2` columns -/

/-- Real `r × (r + 2)` Parseval frames whose columns sum to zero. -/
def centered (r : ℕ) : Set (Matrix (Fin r) (Fin (r + 2)) ℝ) :=
  {F | F ∈ parseval ℝ r (r + 2) ∧ F *ᵥ (fun _ => (1 : ℝ)) = 0}

/-- `t` is a unit vector with entry sum zero, and `Fᴴ * F` is the orthogonal projection onto the complement of the span
of the all-ones vector and `t`. -/
def IsSpacing (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (t : Fin (r + 2) → ℝ) : Prop :=
  ∑ i, t i = 0 ∧ ∑ i, t i ^ 2 = 1 ∧
    ∀ i j, (Fᴴ * F) i j = (if i = j then 1 else 0) - 1 / ((r : ℝ) + 2) - t i * t j

/-- `12 / (n² (n² - 1))` with `n = r + 2`. -/
noncomputable def value (r : ℕ) : ℝ := 12 / (((r : ℝ) + 2) ^ 2 * (((r : ℝ) + 2) ^ 2 - 1))

/-- The row projection of the equally spaced frame, with `n = r + 2` and columns `i = 0, …, n - 1`:
`δ i j - 1 / n - 3 (2 i - (n - 1)) (2 j - (n - 1)) / (n (n² - 1))`. -/
noncomputable def equalProj (r : ℕ) : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - 1 / ((r : ℝ) + 2) -
    3 * (2 * ((i : ℕ) : ℝ) - ((r : ℝ) + 1)) * (2 * ((j : ℕ) : ℝ) - ((r : ℝ) + 1)) /
      (((r : ℝ) + 2) * (((r : ℝ) + 2) ^ 2 - 1))

/-- With `n = r + 2`: `1 / (n² (n² - 1) / 12 + (k + 1) (n - (k + 1)) (R - 1) (n + R - 1))`. The index `k` counts gaps
from `0`, so `k + 1` points lie to the left of gap `k`. -/
noncomputable def gapBound (r : ℕ) (k : Fin (r + 1)) (R : ℝ) : ℝ :=
  1 / (((r : ℝ) + 2) ^ 2 * (((r : ℝ) + 2) ^ 2 - 1) / 12 +
    (((k : ℕ) : ℝ) + 1) * (((r : ℝ) + 2) - (((k : ℕ) : ℝ) + 1)) * (R - 1) * (((r : ℝ) + 2) + R - 1))

/-! ### 1: points on a line -/

theorem exists_spacing (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (hF : F ∈ centered r) : ∃ t, IsSpacing F t := by sorry

/-- Every unit vector with entry sum zero occurs. -/
theorem exists_frame_of_spacing (t : Fin (r + 2) → ℝ) (h0 : ∑ i, t i = 0) (h1 : ∑ i, t i ^ 2 = 1) :
    ∃ F ∈ centered r, IsSpacing F t := by sorry

/-- The squared minor on the columns other than `i` and `j`. -/
theorem minor_eq (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (hF : F ∈ centered r) (t : Fin (r + 2) → ℝ)
    (ht : IsSpacing F t) (c : Fin r ↪o Fin (r + 2)) {i j : Fin (r + 2)} (hij : i ≠ j)
    (hc : Set.range c = {i, j}ᶜ) : minor F c = (t j - t i) ^ 2 / ((r : ℝ) + 2) := by sorry

/-! ### 2: the optimum -/

theorem least_le_value (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (hF : F ∈ centered r) : least F ≤ value r := by sorry

/-- **The value.** The largest least squared minor of a centered real `r × n` Parseval frame, `n = r + 2`, is
`12 / (n² (n² - 1))`. -/
theorem isGreatest_value (r : ℕ) : IsGreatest (least '' centered r) (value r) := by sorry

/-- The optimal frames are those with equally spaced `t`, in some order. -/
theorem least_eq_value_iff (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (hF : F ∈ centered r) :
    least F = value r ↔ ∃ σ : Equiv.Perm (Fin (r + 2)), Fᴴ * F = (equalProj r).submatrix σ σ := by sorry

/-- The optimal frame is unique up to an orthogonal matrix on the left and the order of the columns. -/
theorem optimum_unique (F G : Matrix (Fin r) (Fin (r + 2)) ℝ) (hF : F ∈ centered r) (hG : G ∈ centered r)
    (hF' : least F = value r) (hG' : least G = value r) :
    ∃ (A : Matrix (Fin r) (Fin r) ℝ) (σ : Equiv.Perm (Fin (r + 2))),
      A * Aᵀ = 1 ∧ G = A * F.submatrix id σ := by sorry

/-! ### 3: the bound with one enlarged gap -/

/-- If `t` is increasing with least gap `h` and gap number `k` is `R * h`, the least squared minor is at most
`gapBound r k R`. -/
theorem least_le_gapBound (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (hF : F ∈ centered r) (t : Fin (r + 2) → ℝ)
    (ht : IsSpacing F t) {h R : ℝ} (hh : 0 < h) (hgap : ∀ i : Fin (r + 1), h ≤ t i.succ - t i.castSucc)
    (hatt : ∃ i : Fin (r + 1), t i.succ - t i.castSucc = h) (k : Fin (r + 1))
    (hk : t k.succ - t k.castSucc = R * h) : least F ≤ gapBound r k R := by sorry

/-- Equality holds exactly when every other gap equals `h`. -/
theorem gapBound_eq_iff (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (hF : F ∈ centered r) (t : Fin (r + 2) → ℝ)
    (ht : IsSpacing F t) {h R : ℝ} (hh : 0 < h) (hgap : ∀ i : Fin (r + 1), h ≤ t i.succ - t i.castSucc)
    (hatt : ∃ i : Fin (r + 1), t i.succ - t i.castSucc = h) (k : Fin (r + 1))
    (hk : t k.succ - t k.castSucc = R * h) :
    least F = gapBound r k R ↔ ∀ i : Fin (r + 1), i ≠ k → t i.succ - t i.castSucc = h := by sorry

/-- The bound is attained for every position `k` and every ratio `R ≥ 1`. -/
theorem gapBound_attained (hr : 1 ≤ r) (k : Fin (r + 1)) {R : ℝ} (hR : 1 ≤ R) :
    ∃ F ∈ centered r, ∃ (t : Fin (r + 2) → ℝ) (h : ℝ), IsSpacing F t ∧ 0 < h ∧
      (∀ i : Fin (r + 1), i ≠ k → t i.succ - t i.castSucc = h) ∧ t k.succ - t k.castSucc = R * h ∧
        least F = gapBound r k R := by sorry

/-! ### 4: frames with exact entries -/

/-- The optimal frame with one row and three columns. -/
noncomputable def threeFrame : Matrix (Fin 1) (Fin 3) ℝ := !![√6 / 6, -(√6 / 3), √6 / 6]

/-- The optimal frame with two rows and four columns. -/
noncomputable def fourFrame : Matrix (Fin 2) (Fin 4) ℝ :=
  !![1 / 2, -(1 / 2), -(1 / 2), 1 / 2;
     √5 / 10, -(3 * √5 / 10), 3 * √5 / 10, -(√5 / 10)]

theorem threeFrame_spec : threeFrame ∈ centered 1 ∧ least threeFrame = 1 / 6 ∧ value 1 = 1 / 6 := by sorry

theorem fourFrame_spec : fourFrame ∈ centered 2 ∧ least fourFrame = 1 / 20 ∧ value 2 = 1 / 20 := by sorry

end CenteredCodimTwo
