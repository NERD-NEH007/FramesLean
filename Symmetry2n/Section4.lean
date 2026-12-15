/-
Section 4: no rotation by an angle in `(0, π/6]` about `e₃` can be a symmetry of an optimal
configuration (Case E: a pole is empty; Case F: both poles are occupied).
-/
module

public import Symmetry2n.CaseE
public import Symmetry2n.CaseF

@[expose] public section

namespace Symmetry2n

namespace Sec4Hyp

variable {n : ℕ} {a : Fin n → ℝ} {u : Fin n → V3} {m : ℝ} {ω : ℂ} {τ : Fin n → Fin n}

/-- **Section 4.** The hypotheses `Sec4Hyp` are contradictory. -/
theorem false_of_sec4 (H : Sec4Hyp n a u m ω τ) : False := by
  by_cases hN : ∃ i, u i 2 = 1
  · by_cases hS : ∃ i, u i 2 = -1
    · obtain ⟨iN, hiN⟩ := hN
      obtain ⟨iS, hiS⟩ := hS
      exact H.caseF hiN hiS
    · push_neg at hS
      exact H.caseE (ε := -1) (by norm_num) hS
  · push_neg at hN
    exact H.caseE (ε := 1) (by norm_num) hN

end Sec4Hyp

end Symmetry2n
