module

public import SharpMoment38.Headline

/-!
# Statement pins and axiom audit

Each `example` below fails to compile if a headline theorem's type drifts from the
statement in `Statement.lean`, or if a statement in `Statement.lean` drifts from the
paper's wording as unfolded here.  The `#print axioms` lines must show only
`propext`, `Classical.choice` and `Quot.sound`.
-/

namespace SharpMoment38

open Matrix

/-! ### The statements, unfolded -/

example : SharpMomentLowerBound =
    ∀ Φ : Matrix (Fin 3) (Fin 8) ℂ, Φ * Φᴴ = 1 →
      (1 : ℝ) / 48 ≤ ∑ T ∈ (Finset.univ : Finset (Fin 8)).powersetCard 3, qT Φ T ^ 2 := rfl

example : SharpMomentMin =
    IsLeast {m : ℝ | ∃ Φ : Matrix (Fin 3) (Fin 8) ℂ, Φ * Φᴴ = 1 ∧
      ∑ T ∈ (Finset.univ : Finset (Fin 8)).powersetCard 3, qT Φ T ^ 2 = m} (1 / 48) := rfl

example : MomentNineMin =
    IsLeast {m : ℝ | ∃ Φ : Matrix (Fin 3) (Fin 9) ℂ, Φ * Φᴴ = 1 ∧
      ∑ T ∈ (Finset.univ : Finset (Fin 9)).powersetCard 3, qT Φ T ^ 2 = m} (1 / 72) := rfl

example : SharpMomentEquality =
    ∀ Φ : Matrix (Fin 3) (Fin 8) ℂ, IsParseval Φ →
      (moment2 Φ = 1 / 48 ↔ IsWhitenedSICDeletion Φ) := rfl

example {n : ℕ} (Φ : Matrix (Fin 3) (Fin n) ℂ) (T : Finset (Fin n)) :
    qT Φ T = if h : T.card = 3 then
      Complex.normSq (Φ.submatrix id (T.orderEmbOfFin h)).det else 0 := rfl

/-! ### The theorems, pinned to the statements -/

#check (sharpMomentLowerBound : SharpMomentLowerBound)
#check (sharpMomentMin : SharpMomentMin)
#check (momentNineMin : MomentNineMin)
#check (sharpMomentEquality : SharpMomentEquality)
#check (whitenedSICDeletion_attains : ∃ Φ : Matrix (Fin 3) (Fin 8) ℂ,
  IsParseval Φ ∧ IsWhitenedSICDeletion Φ ∧ moment2 Φ = 1 / 48)

example : type_of% sharpMomentLowerBound = SharpMomentLowerBound := rfl
example : type_of% sharpMomentMin = SharpMomentMin := rfl
example : type_of% momentNineMin = MomentNineMin := rfl
example : type_of% sharpMomentEquality = SharpMomentEquality := rfl
example : type_of% whitenedSICDeletion_attains = ∃ Φ : Matrix (Fin 3) (Fin 8) ℂ,
    IsParseval Φ ∧ IsWhitenedSICDeletion Φ ∧ moment2 Φ = 1 / 48 := rfl

/-! ### Axiom audit -/

#print axioms sharpMomentLowerBound
#print axioms sharpMomentMin
#print axioms momentNineMin
#print axioms sharpMomentEquality
#print axioms whitenedSICDeletion_attains

end SharpMoment38
