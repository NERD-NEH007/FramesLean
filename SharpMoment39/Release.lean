import SharpMoment39.Statement
import SharpMoment39.Headline

/-! The nine-column equality case and the `n ≥ 10` bound, in the form of the pinned
statements of `SharpMoment39/Statement.lean`. -/
namespace SharpMoment39.Release
open Matrix

theorem momentNineEquality : SharpMoment39.MomentNineEquality :=
  _root_.SharpMoment39.momentNineEquality

theorem momentTenStrict : SharpMoment39.MomentTenStrict :=
  _root_.SharpMoment39.momentTenStrict

theorem scaledSIC_attains :
    ∃ Φ : Matrix (Fin 3) (Fin 9) ℂ, SharpMoment38.IsParseval Φ ∧ SharpMoment39.IsScaledSIC Φ ∧
      SharpMoment38.moment2 Φ = 1 / 72 :=
  _root_.SharpMoment39.scaledSIC_attains

end SharpMoment39.Release

