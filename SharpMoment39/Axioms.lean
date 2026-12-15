module

public import SharpMoment39.Headline

/-!
# Statement pins and axiom audit

Each `example` fails to compile if a headline theorem's type drifts from `Statement.lean`,
or a statement drifts from its unfolded wording below.  The `#print axioms` lines must show
only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace SharpMoment39

open Matrix SharpMoment38

/-! ### The statements, unfolded -/

example : MomentNineEquality =
    ∀ Φ : Matrix (Fin 3) (Fin 9) ℂ, Φ * Φᴴ = 1 →
      (∑ T ∈ (Finset.univ : Finset (Fin 9)).powersetCard 3, qT Φ T ^ 2 = 1 / 72 ↔
        ∃ v : Fin 9 → Fin 3 → ℂ,
          ((∀ i, star (v i) ⬝ᵥ v i = 1) ∧
            ∀ i j, i ≠ j → Complex.normSq (star (v i) ⬝ᵥ v j) = 1 / 4) ∧
          ∃ U ∈ Matrix.unitaryGroup (Fin 3) ℂ,
            ∀ j, (fun r => Φ r j) = ((Real.sqrt 3 : ℂ)⁻¹) • (U *ᵥ v j)) := rfl

example : MomentTenStrict =
    ∀ n : ℕ, 10 ≤ n → ∀ Φ : Matrix (Fin 3) (Fin n) ℂ, Φ * Φᴴ = 1 →
      (7 : ℝ) / 6 < (n.choose 3 : ℝ) *
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 3, qT Φ T ^ 2 := rfl

/-! ### The theorems, pinned to the statements -/

#check (momentNineEquality : MomentNineEquality)
#check (momentTenStrict : MomentTenStrict)
#check (scaledSIC_attains : ∃ Φ : Matrix (Fin 3) (Fin 9) ℂ,
  IsParseval Φ ∧ IsScaledSIC Φ ∧ moment2 Φ = 1 / 72)

example : type_of% momentNineEquality = MomentNineEquality := rfl
example : type_of% momentTenStrict = MomentTenStrict := rfl
example : type_of% scaledSIC_attains = ∃ Φ : Matrix (Fin 3) (Fin 9) ℂ,
    IsParseval Φ ∧ IsScaledSIC Φ ∧ moment2 Φ = 1 / 72 := rfl

/-! ### Axiom audit -/

#print axioms momentNineEquality
#print axioms momentTenStrict
#print axioms scaledSIC_attains

end SharpMoment39

