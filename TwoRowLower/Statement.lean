import FramesCeiling.Statement

/-! Pinned statements for two explicit lower bounds on complex two-row Parseval frames, in the style of
`TwoRow/Statement.lean`. `M` is `FramesCeiling.M` of the pinned `FramesCeiling/Statement.lean`. -/
namespace TwoRowLower
namespace Statement
open FramesCeiling

/-- M_C(2,7) ≥ 1/(25 + 2√5). -/
def seven_lower : Prop := 1 / (25 + 2 * Real.sqrt 5) ≤ M ℂ 2 7

/-- The number R of the nine-column bound exists and is unique: exactly one real R > 1 has (R − 1)⁴ = 2R². -/
def nine_root : Prop := ∃! R : ℝ, 1 < R ∧ (R - 1) ^ 4 = 2 * R ^ 2

/-- M_C(2,9) ≥ L9 = 1/(4(1 + R) + 16(2 + √2/2)), where R > 1 is the root of (R − 1)⁴ = 2R². -/
def nine_lower : Prop :=
  ∀ R : ℝ, 1 < R → (R - 1) ^ 4 = 2 * R ^ 2 →
    1 / (4 * (1 + R) + 16 * (2 + Real.sqrt 2 / 2)) ≤ M ℂ 2 9

end Statement
end TwoRowLower
