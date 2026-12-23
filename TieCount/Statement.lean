import BalanceLaw.Statement
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
How few ties can hold an optimum: lower bounds for the number of positively weighted ties in a balance, and the complete
answer for real frames with two rows. Definitions are those of `BalanceLaw/Statement.lean`, unchanged.
-/
namespace TieCount
open Matrix BalanceLaw

variable {𝕂 : Type*} [RCLike 𝕂] {r n : ℕ}

/-- The column sets that carry positive weight. -/
def support (w : (Fin r ↪o Fin n) → ℝ) : Set (Fin r ↪o Fin n) := {c | w c ≠ 0}

/-- Column `i` is a leaf on `c`: `c` is the only weighted set through `i`. -/
def IsLeaf (w : (Fin r ↪o Fin n) → ℝ) (i : Fin n) (c : Fin r ↪o Fin n) : Prop :=
  c ∈ support w ∧ i ∈ Set.range c ∧ ∀ d ∈ support w, i ∈ Set.range d → d = c

/-! ### Z1: the leaf lemma and the free bounds -/

/-- Every column lies in some weighted set. -/
theorem covered (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hF : F ∈ parseval 𝕂 r n)
    (hr : 1 ≤ r) (hp : 0 < least F) (hb : Balanced F w) (i : Fin n) : ∃ c ∈ support w, i ∈ Set.range c := by sorry

/-- All leaves lie on one and the same weighted set. -/
theorem leaves_on_one_set (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hF : F ∈ parseval 𝕂 r n)
    (hr : 1 < r) (hp : 0 < least F) (hb : Balanced F w) {i j : Fin n} {c d : Fin r ↪o Fin n}
    (hi : IsLeaf w i c) (hj : IsLeaf w j d) : c = d := by sorry

/-- At least `(2n - r) / r` weighted ties. -/
theorem free_bound (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hF : F ∈ parseval 𝕂 r n)
    (hr : 1 < r) (hp : 0 < least F) (hb : Balanced F w) : 2 * n ≤ r * ((support w).ncard + 1) := by sorry

/-- The complementary bound: at least `(n + r) / (n - r)` weighted ties. -/
theorem free_bound_compl (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hF : F ∈ parseval 𝕂 r n)
    (hr : 1 ≤ r) (hrn : r + 1 < n) (hp : 0 < least F) (hb : Balanced F w) :
    2 * n ≤ (n - r) * ((support w).ncard + 1) := by sorry

/-! ### Z2: real frames with two rows have no false peaks -/

/-- Every local maximizer with positive least minor has the global value and exactly `n` ties. -/
theorem two_rows_local_max (hn : 3 ≤ n) (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F ∈ parseval ℝ 2 n)
    (hp : 0 < least F) (hmax : IsLocalMaxOn least (parseval ℝ 2 n) F) :
    least F = 4 / (n : ℝ) ^ 2 * Real.sin (Real.pi / n) ^ 2 ∧ {c | minor F c = least F}.ncard = n := by sorry

/-! ### Z3: the closed bound -/

/-- In the closed problem at least `2(n - 1) / (2r - 1)` weighted ties. -/
theorem closed_bound (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hF : F ∈ closedParseval 𝕂 r n)
    (hr : 1 < r) (hrn : r < n) (hp : 0 < least F) (hw : IsTieWeight F w)
    (hb : ∀ v : Fin n → 𝕂, (Fᴴ * F) *ᵥ v = v → ∑ i, v i = 0 → average F w *ᵥ v = v) :
    2 * (n - 1) ≤ (2 * r - 1) * (support w).ncard := by sorry

end TieCount
