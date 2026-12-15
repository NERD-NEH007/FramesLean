import FramesCeiling.Statement

/-! Pinned statements for deletion monotonicity: deleting one column of a complex d × n Parseval frame
and whitening the rest gives C(n − 1, d) · M_C(d, n − 1) ≥ C(n, d) · M_C(d, n). `M` is `FramesCeiling.M` of the
pinned `FramesCeiling/Statement.lean`; nothing here changes an existing definition. -/
namespace DeletionMono
namespace Statement
open FramesCeiling

/-- Headline: for every d ≥ 1 and n ≥ d + 2, C(n − 1, d) · M_C(d, n − 1) ≥ C(n, d) · M_C(d, n).
(Equivalently `rho ℂ d n ≤ rho ℂ d (n - 1)`, since `rho` is `C(n, d) · M` by definition.) -/
def deletion_monotone : Prop :=
  ∀ d n : ℕ, 1 ≤ d → d + 2 ≤ n →
    (n.choose d : ℝ) * M ℂ d n ≤ ((n - 1).choose d : ℝ) * M ℂ d (n - 1)

/-- Pointwise form behind the headline: if some complex d × n Parseval frame has every squared d × d minor at least
`t`, then some complex d × (n − 1) Parseval frame has every squared minor at least `t · n / (n − d)`. -/
def deletion_floor : Prop :=
  ∀ d n : ℕ, 1 ≤ d → d + 2 ≤ n → ∀ t : ℝ,
    FeasibleFloor ℂ d n t → FeasibleFloor ℂ d (n - 1) (t * n / ((n : ℝ) - d))

end Statement
end DeletionMono
