import BalanceLaw.Statement
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
Real frames with two rows: balance is sufficient, and the rank-two value is the largest. Two statements, pinned with
`sorry` and proved in `TieCount/Proof.lean`; `TieCount/Release.lean` restates them and ties each to its pin. Definitions
are those of `BalanceLaw/Statement.lean`, unchanged. Compare `TieCount.two_rows_local_max` in `TieCount/Statement.lean`,
which starts from a local maximizer instead of a balance.
-/
namespace TieCount
open Matrix BalanceLaw

variable {n : ℕ}

/-- A balanced real `2 × n` Parseval frame with positive least minor (`n ≥ 3`) has least minor
`(4 / n²) sin² (π / n)` and exactly `n` ties. -/
theorem two_rows_balanced (hn : 3 ≤ n) (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F * Fᴴ = 1) (hp : 0 < least F)
    (w : (Fin 2 ↪o Fin n) → ℝ) (hb : Balanced F w) :
    least F = 4 / (n : ℝ) ^ 2 * Real.sin (Real.pi / n) ^ 2 ∧ {c | minor F c = least F}.ncard = n := by sorry

/-- Every real `2 × n` Parseval frame (`n ≥ 2`) has least minor at most `(4 / n²) sin² (π / n)`. -/
theorem two_rows_le (hn : 2 ≤ n) (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F * Fᴴ = 1) :
    least F ≤ 4 / (n : ℝ) ^ 2 * Real.sin (Real.pi / n) ^ 2 := by sorry

end TieCount
