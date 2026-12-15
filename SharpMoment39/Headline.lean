module

public import SharpMoment39.Ten

/-!
# Headline theorems

* `momentNineEquality : MomentNineEquality` (Q1, in `NineEq.lean`);
* `momentTenStrict : MomentTenStrict` (Q2, in `Ten.lean`);
* `scaledSIC_attains`: some Parseval frame with 3 rows and 9 columns is a scaled SIC with
  `∑ q_T² = 1/72` (so the equality case is not empty).
-/

@[expose] public section

namespace SharpMoment39

open Matrix SharpMoment38

theorem scaledSIC_attains : ∃ Φ : Matrix (Fin 3) (Fin 9) ℂ,
    IsParseval Φ ∧ IsScaledSIC Φ ∧ moment2 Φ = 1 / 72 := by
  obtain ⟨Φ, hΦ, h⟩ := momentNineMin.1
  exact ⟨Φ, hΦ, scaledSIC_of_moment Φ hΦ h, h⟩

end SharpMoment39

