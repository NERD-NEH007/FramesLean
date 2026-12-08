/-
FramesTau.Release2: the attainment `F0_tau` of `FramesTau/Statement.lean`, restated word for word under
`FramesTau.Release2`, tied to the pinned statement by `rfl` on its type, and closed by F0Tau.lean. Release.lean
(tau_bound) is not changed; this file only adds the second pinned theorem.
-/
import FramesTau.F0Tau

namespace FramesTau.Release2
open Frames36 Matrix

/-- **Attainment**: `τ(F0) ≥ 1/2 - 1/√6` for the two-MUB frame `F0` of Frames36. -/
theorem F0_tau : ∀ t ∈ triples, ∀ ψ : Fin 3 → ℂ,
    (1 / 2 - 1 / Real.sqrt 6) * ∑ r, Complex.normSq (ψ r) ≤
      Complex.normSq (∑ r, star (F0 r t.1) * ψ r) + Complex.normSq (∑ r, star (F0 r t.2.1) * ψ r)
        + Complex.normSq (∑ r, star (F0 r t.2.2) * ψ r) :=
  F0_tau_proof

example : (type_of% @FramesTau.Release2.F0_tau) = (type_of% @FramesTau.F0_tau) := rfl

end FramesTau.Release2
