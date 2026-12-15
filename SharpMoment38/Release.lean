import SharpMoment38.Statement
import SharpMoment38.Headline

/-! The sharp moment results in the form of the pinned statements of `SharpMoment38/Statement.lean`. -/
namespace SharpMoment38.Release
open Matrix

theorem sharpMomentLowerBound :
    ∀ Φ : Matrix (Fin 3) (Fin 8) ℂ, SharpMoment38.IsParseval Φ → (1 : ℝ) / 48 ≤ SharpMoment38.moment2 Φ :=
  _root_.SharpMoment38.sharpMomentLowerBound

theorem sharpMomentMin :
    IsLeast {m : ℝ | ∃ Φ : Matrix (Fin 3) (Fin 8) ℂ, SharpMoment38.IsParseval Φ ∧ SharpMoment38.moment2 Φ = m}
      (1 / 48) :=
  _root_.SharpMoment38.sharpMomentMin

theorem sharpMomentEquality :
    ∀ Φ : Matrix (Fin 3) (Fin 8) ℂ, SharpMoment38.IsParseval Φ →
      (SharpMoment38.moment2 Φ = 1 / 48 ↔ SharpMoment38.IsWhitenedSICDeletion Φ) :=
  _root_.SharpMoment38.sharpMomentEquality

theorem momentNineMin :
    IsLeast {m : ℝ | ∃ Φ : Matrix (Fin 3) (Fin 9) ℂ, SharpMoment38.IsParseval Φ ∧ SharpMoment38.moment2 Φ = m}
      (1 / 72) :=
  _root_.SharpMoment38.momentNineMin

theorem whitenedSICDeletion_attains :
    ∃ Φ : Matrix (Fin 3) (Fin 8) ℂ, SharpMoment38.IsParseval Φ ∧ SharpMoment38.IsWhitenedSICDeletion Φ ∧
      SharpMoment38.moment2 Φ = 1 / 48 :=
  _root_.SharpMoment38.whitenedSICDeletion_attains

example : (type_of% @SharpMoment38.Release.sharpMomentLowerBound) = SharpMoment38.SharpMomentLowerBound := rfl
example : (type_of% @SharpMoment38.Release.sharpMomentMin) = SharpMoment38.SharpMomentMin := rfl
example : (type_of% @SharpMoment38.Release.sharpMomentEquality) = SharpMoment38.SharpMomentEquality := rfl
example : (type_of% @SharpMoment38.Release.momentNineMin) = SharpMoment38.MomentNineMin := rfl

end SharpMoment38.Release
