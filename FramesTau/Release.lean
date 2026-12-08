/-
FramesTau.Release: the bound on tau of `FramesTau/Statement.lean`, restated word for word under `FramesTau.Release`,
tied to the pinned statement by `rfl` on its type, and closed by the proof in TauBound.lean.
Statement.lean keeps its own `sorry`s (`#print axioms` on the pinned name shows sorryAx, which is
the audit's built-in check). The attainment `F0_tau` is released in Release2.lean.
The axiom audit (AxiomAudit.lean) runs on the names below.
-/
import FramesTau.TauBound

namespace FramesTau.Release
open Frames36 Matrix

/-- **The bound on τ**: `τ(F) ≤ 1/2 - 1/√6` for every complex 3 x 6 Parseval frame `F`. -/
theorem tau_bound (F : Matrix (Fin 3) (Fin 6) ℂ) (hF : F * Fᴴ = 1) :
    ∃ t ∈ triples, ∃ ψ : Fin 3 → ℂ, ψ ≠ 0 ∧
      Complex.normSq (∑ r, star (F r t.1) * ψ r) + Complex.normSq (∑ r, star (F r t.2.1) * ψ r)
          + Complex.normSq (∑ r, star (F r t.2.2) * ψ r)
        ≤ (1 / 2 - 1 / Real.sqrt 6) * ∑ r, Complex.normSq (ψ r) :=
  tau_bound_proof F hF

example : (type_of% @FramesTau.Release.tau_bound) = (type_of% @FramesTau.tau_bound) := rfl

end FramesTau.Release
