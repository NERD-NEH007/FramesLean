import FramesCeiling.Statement

/-! Pinned statements for the square-antiprism lower bound M_C(2,8) ≥ (4 − √2)/112, in the style of
`TwoRowLower/Statement.lean`. `M` is `FramesCeiling.M` of the pinned `FramesCeiling/Statement.lean`.

The frame is the explicit one of the paper (Zenodo 10.5281/zenodo.25130776, "Attainment at eight"): with
s = 1/(1 + 2√2) = (2√2 − 1)/7, z_k = (−1)^k √s and φ_k = kπ/4 (k = 0, …, 7), column k is
f_k = (1/2)(√((1 + z_k)/2), e^{iφ_k} √((1 − z_k)/2)). The phases e^{ikπ/4} are written out as the exact complex
numbers 1, (√2/2)(1 + i), i, (√2/2)(−1 + i), −1, (√2/2)(−1 − i), −i, (√2/2)(1 − i); every squared minor lies in
ℚ(√2). -/
namespace Antiprism8
open FramesCeiling Matrix

/-- s = 1/(1 + 2√2), written as (2√2 − 1)/7. -/
noncomputable def s : ℝ := (2 * Real.sqrt 2 - 1) / 7

/-- The heights z_k = (−1)^k √s. -/
noncomputable def z (k : Fin 8) : ℝ := (-1) ^ (k : ℕ) * Real.sqrt s

/-- The phases e^{ikπ/4}, k = 0, …, 7. -/
noncomputable def phase : Fin 8 → ℂ :=
  ![1, ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩, Complex.I, ⟨-(Real.sqrt 2 / 2), Real.sqrt 2 / 2⟩, -1,
    ⟨-(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2)⟩, -Complex.I, ⟨Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)⟩]

/-- The square-antiprism frame: column k is (1/2)(√((1 + z_k)/2), e^{ikπ/4} √((1 − z_k)/2)). -/
noncomputable def frame : Matrix (Fin 2) (Fin 8) ℂ :=
  Matrix.of ![fun k => ((Real.sqrt ((1 + z k) / 2) / 2 : ℝ) : ℂ),
    fun k => phase k * ((Real.sqrt ((1 - z k) / 2) / 2 : ℝ) : ℂ)]

namespace Statement

/-- The explicit frame is Parseval and every squared 2 × 2 minor is at least (4 − √2)/112. -/
def antiprism_frame : Prop :=
  frame * frameᴴ = 1 ∧
    ∀ c : Fin 2 ↪o Fin 8, (4 - Real.sqrt 2) / 112 ≤ ‖(frame.submatrix id c).det‖ ^ 2

/-- M_C(2,8) ≥ (4 − √2)/112. -/
def eight_lower : Prop := (4 - Real.sqrt 2) / 112 ≤ M ℂ 2 8

end Statement
end Antiprism8
