import SpinorValue.Release

/-!
Conditions of `value` that do not change the number: the same greatest element is obtained when evenness is dropped
from the set, and also when purity is dropped.
-/
namespace SpinorValue.Extras

theorem value_without_isEven {𝕂 : Type*} [RCLike 𝕂] (n : ℕ) :
    IsGreatest {m : ℝ | ∃ ψ : Finset (Fin n) → 𝕂, IsPure ψ ∧ ∀ T ∈ evens n, m ≤ share ψ T}
      (1 / 2 ^ (n - 1)) := by
  refine ⟨⟨flat, SpinorValue.Release.flat_pure, fun T hT => (SpinorValue.Release.flat_share T hT).ge⟩, ?_⟩
  rintro m ⟨ψ, -, h⟩
  obtain ⟨T, hT, hle⟩ := SpinorValue.Release.exists_share_le ψ
  exact (h T hT).trans hle

theorem value_without_isPure {𝕂 : Type*} [RCLike 𝕂] (n : ℕ) :
    IsGreatest {m : ℝ | ∃ ψ : Finset (Fin n) → 𝕂, IsEven ψ ∧ ∀ T ∈ evens n, m ≤ share ψ T}
      (1 / 2 ^ (n - 1)) := by
  refine ⟨⟨flat, SpinorValue.Release.flat_isEven, fun T hT => (SpinorValue.Release.flat_share T hT).ge⟩, ?_⟩
  rintro m ⟨ψ, -, h⟩
  obtain ⟨T, hT, hle⟩ := SpinorValue.Release.exists_share_le ψ
  exact (h T hT).trans hle

end SpinorValue.Extras

#print axioms SpinorValue.Extras.value_without_isEven
#print axioms SpinorValue.Extras.value_without_isPure
