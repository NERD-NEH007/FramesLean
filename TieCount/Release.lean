import TieCount.Statement
import TieCount.Proof
import TieCount.RankTwoStatement

/-!
The six theorems pinned in `TieCount/Statement.lean` and the two pinned in
`TieCount/RankTwoStatement.lean`, each restated word for word and proved from
`TieCount/Proof.lean`. After each one, an example checks with `rfl` that the released theorem has the type of the pinned one.
-/

namespace TieCount.Release
open Matrix BalanceLaw TieCount

universe u

variable {𝕂 : Type*} [RCLike 𝕂] {r n : ℕ}

/-! ### Z1: the leaf lemma and the free bounds -/

/-- Every column lies in some weighted set. -/
theorem covered (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hF : F ∈ parseval 𝕂 r n)
    (hr : 1 ≤ r) (hp : 0 < least F) (hb : Balanced F w) (i : Fin n) : ∃ c ∈ support w, i ∈ Set.range c :=
  TieCount.Proof.covered F w hF hr hp hb i

example : type_of% @TieCount.Release.covered.{u} = type_of% @TieCount.covered.{u} := rfl

/-- All leaves lie on one and the same weighted set. -/
theorem leaves_on_one_set (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hF : F ∈ parseval 𝕂 r n)
    (hr : 1 < r) (hp : 0 < least F) (hb : Balanced F w) {i j : Fin n} {c d : Fin r ↪o Fin n}
    (hi : IsLeaf w i c) (hj : IsLeaf w j d) : c = d :=
  TieCount.Proof.leaves_on_one_set F w hF hr hp hb hi hj

example : type_of% @TieCount.Release.leaves_on_one_set.{u} = type_of% @TieCount.leaves_on_one_set.{u} := rfl

/-- At least `(2n - r) / r` weighted ties. -/
theorem free_bound (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hF : F ∈ parseval 𝕂 r n)
    (hr : 1 < r) (hp : 0 < least F) (hb : Balanced F w) : 2 * n ≤ r * ((support w).ncard + 1) :=
  TieCount.Proof.free_bound F w hF hr hp hb

example : type_of% @TieCount.Release.free_bound.{u} = type_of% @TieCount.free_bound.{u} := rfl

/-- The complementary bound: at least `(n + r) / (n - r)` weighted ties. -/
theorem free_bound_compl (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hF : F ∈ parseval 𝕂 r n)
    (hr : 1 ≤ r) (hrn : r + 1 < n) (hp : 0 < least F) (hb : Balanced F w) :
    2 * n ≤ (n - r) * ((support w).ncard + 1) :=
  TieCount.Proof.free_bound_compl F w hF hr hrn hp hb

example : type_of% @TieCount.Release.free_bound_compl.{u} = type_of% @TieCount.free_bound_compl.{u} := rfl

/-! ### Z2: real frames with two rows have no false peaks -/

/-- Every local maximizer with positive least minor has the global value and exactly `n` ties. -/
theorem two_rows_local_max (hn : 3 ≤ n) (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F ∈ parseval ℝ 2 n)
    (hp : 0 < least F) (hmax : IsLocalMaxOn least (parseval ℝ 2 n) F) :
    least F = 4 / (n : ℝ) ^ 2 * Real.sin (Real.pi / n) ^ 2 ∧ {c | minor F c = least F}.ncard = n :=
  TieCount.Proof.two_rows_local_max hn F hF hp hmax

example : type_of% @TieCount.Release.two_rows_local_max = type_of% @TieCount.two_rows_local_max := rfl

/-! ### Z3: the closed bound -/

/-- In the closed problem at least `2(n - 1) / (2r - 1)` weighted ties. -/
theorem closed_bound (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hF : F ∈ closedParseval 𝕂 r n)
    (hr : 1 < r) (hrn : r < n) (hp : 0 < least F) (hw : IsTieWeight F w)
    (hb : ∀ v : Fin n → 𝕂, (Fᴴ * F) *ᵥ v = v → ∑ i, v i = 0 → average F w *ᵥ v = v) :
    2 * (n - 1) ≤ (2 * r - 1) * (support w).ncard :=
  TieCount.Proof.closed_bound F w hF hr hrn hp hw hb

example : type_of% @TieCount.Release.closed_bound.{u} = type_of% @TieCount.closed_bound.{u} := rfl

/-! ### Z2': real frames with two rows, from a balance (pinned in `TieCount/RankTwoStatement.lean`) -/

/-- A balanced real `2 × n` Parseval frame with positive least minor has the rank-two value and exactly `n` ties. -/
theorem two_rows_balanced (hn : 3 ≤ n) (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F * Fᴴ = 1) (hp : 0 < least F)
    (w : (Fin 2 ↪o Fin n) → ℝ) (hb : Balanced F w) :
    least F = 4 / (n : ℝ) ^ 2 * Real.sin (Real.pi / n) ^ 2 ∧ {c | minor F c = least F}.ncard = n :=
  TieCount.Proof.two_rows_balanced hn F hF hp w hb

example : type_of% @TieCount.Release.two_rows_balanced = type_of% @TieCount.two_rows_balanced := rfl

/-- Every real `2 × n` Parseval frame has least minor at most the rank-two value. -/
theorem two_rows_le (hn : 2 ≤ n) (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F * Fᴴ = 1) :
    least F ≤ 4 / (n : ℝ) ^ 2 * Real.sin (Real.pi / n) ^ 2 :=
  TieCount.Proof.two_rows_le hn F hF

example : type_of% @TieCount.Release.two_rows_le = type_of% @TieCount.two_rows_le := rfl

end TieCount.Release
