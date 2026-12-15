module

public import SharpMoment38.Nine
public import SharpMoment38.Equality

/-!
# Headline theorems

* `sharpMomentLowerBound : SharpMomentLowerBound` (in `Main.lean`);
* `sharpMomentMin : SharpMomentMin`;
* `momentNineMin : MomentNineMin`;
* `sharpMomentEquality : SharpMomentEquality` (in `Equality.lean`): a Parseval frame attains
  `1/48` exactly when it is a whitened deletion of a SIC;
* `whitenedSICDeletion_attains`: an explicit whitened deletion of the Hesse SIC is a
  Parseval frame attaining `1/48` (so the equality case is not empty).
-/

@[expose] public section

namespace SharpMoment38

/-- **Theorem 1 (sharpness).** `1/48` is the minimum. -/
theorem sharpMomentMin : SharpMomentMin := by
  refine ⟨⟨Phi8, Phi8_parseval, moment2_Phi8⟩, ?_⟩
  rintro m ⟨Φ, hΦ, rfl⟩
  exact sharpMomentLowerBound Φ hΦ

/-- **Corollary (`n = 9`).** `1/72` is the minimum for nine columns. -/
theorem momentNineMin : MomentNineMin := by
  refine ⟨⟨Phi9, Phi9_parseval, moment2_Phi9⟩, ?_⟩
  rintro m ⟨Φ, hΦ, rfl⟩
  exact moment_nine_ge Φ hΦ

/-- A whitened deletion of a SIC attains the bound `1/48`. -/
theorem whitenedSICDeletion_attains :
    ∃ Φ : Matrix (Fin 3) (Fin 8) ℂ, IsParseval Φ ∧ IsWhitenedSICDeletion Φ ∧
      moment2 Φ = 1 / 48 :=
  ⟨Phi8, Phi8_parseval, Phi8_deletion, moment2_Phi8⟩

end SharpMoment38
