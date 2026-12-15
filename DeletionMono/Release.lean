import DeletionMono.Statement
import DeletionMono.Proof

/-! The S1 results in the form of the pinned statements of `DeletionMono/Statement.lean`. -/
namespace DeletionMono.Release
open FramesCeiling

theorem deletion_monotone : ∀ d n : ℕ, 1 ≤ d → d + 2 ≤ n →
    (n.choose d : ℝ) * M ℂ d n ≤ ((n - 1).choose d : ℝ) * M ℂ d (n - 1) :=
  _root_.DeletionMono.deletion_monotone
theorem deletion_floor : ∀ d n : ℕ, 1 ≤ d → d + 2 ≤ n → ∀ t : ℝ,
    FeasibleFloor ℂ d n t → FeasibleFloor ℂ d (n - 1) (t * n / ((n : ℝ) - d)) :=
  _root_.DeletionMono.deletion_floor

example : type_of% deletion_monotone = Statement.deletion_monotone := rfl
example : type_of% deletion_floor = Statement.deletion_floor := rfl

end DeletionMono.Release
