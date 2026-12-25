import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Bounds.Basic

/-!
The order of the largest least minor of complex Parseval frames with two rows.

For a complex `2 × n` Parseval frame `F` (`F * Fᴴ = 1`), `least F` is the least squared modulus of a `2 × 2` minor, and
`M n` is the largest value of `least` over all such frames. For every `n ≥ 2`

  `2 / n³ ≤ M n ≤ 16 (n - 1) / n⁴`

(`M_bounds`). A column `f` has the vector `bloch f` in `ℝ ^ 3`, of length `energy f = |f 0|² + |f 1|²`. `F` is a Parseval
frame exactly when the energies sum to `2` and the Bloch vectors sum to zero (`mem_parseval_iff`), and the squared
minor of two columns is `(energy f * energy g - ⟨bloch f, bloch g⟩) / 2` (`minor_eq`). The upper bound compares the
areas of disjoint caps on the unit sphere whose radii depend on the energies (`cap_packing`); the lower bound is an
explicit list of points on the sphere, all with energy `2 / n`.

Conventions. Column sets are order embeddings `Fin 2 ↪o Fin n`. The definitions `minor`, `least` and `parseval` and the
`Fintype` instance are verbatim copies of those used for the balance law.

What this file does NOT contain: the value of `M n` for `n ≥ 3`, except that `least_le_average` and
`tetraFrame_spec` together give `M 4 = 1 / 6`; the limit of `n³ M n`; optimal frames; real frames; frames with more than two rows.
-/
namespace TwoRowOrder
open Matrix

/-! ### Verbatim copies of the balance-law definitions -/

variable {𝕂 : Type*} [RCLike 𝕂] {r n : ℕ}

noncomputable instance : Fintype (Fin r ↪o Fin n) := Fintype.ofFinite _

/-- Squared absolute minor on the columns `c`. -/
noncomputable def minor (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) : ℝ :=
  ‖(F.submatrix id c).det‖ ^ 2

/-- The least squared minor. -/
noncomputable def least (F : Matrix (Fin r) (Fin n) 𝕂) : ℝ := ⨅ c : Fin r ↪o Fin n, minor F c

/-- Parseval frames. -/
def parseval (𝕂 : Type*) [RCLike 𝕂] (r n : ℕ) : Set (Matrix (Fin r) (Fin n) 𝕂) := {F | F * Fᴴ = 1}

/-! ### Two rows -/

/-- The largest least squared minor of a complex `2 × n` Parseval frame. -/
noncomputable def M (n : ℕ) : ℝ := sSup (least '' parseval ℂ 2 n)

/-- Column `j` of `F`. -/
def column (F : Matrix (Fin 2) (Fin n) ℂ) (j : Fin n) : Fin 2 → ℂ := fun i => F i j

/-- The squared length of a column. -/
noncomputable def energy (f : Fin 2 → ℂ) : ℝ := Complex.normSq (f 0) + Complex.normSq (f 1)

/-- The Bloch vector of a column, of length `energy f`. -/
noncomputable def bloch (f : Fin 2 → ℂ) : Fin 3 → ℝ :=
  ![2 * (f 0 * star (f 1)).re, 2 * (f 0 * star (f 1)).im, Complex.normSq (f 0) - Complex.normSq (f 1)]

/-! ### 1: columns as vectors in space -/

theorem bloch_dot_self (f : Fin 2 → ℂ) : bloch f ⬝ᵥ bloch f = energy f ^ 2 := by sorry

/-- Every vector of `ℝ ^ 3` is a Bloch vector. -/
theorem bloch_surjective : Function.Surjective bloch := by sorry

theorem mem_parseval_iff (F : Matrix (Fin 2) (Fin n) ℂ) :
    F ∈ parseval ℂ 2 n ↔ ∑ j, energy (column F j) = 2 ∧ ∑ j, bloch (column F j) = 0 := by sorry

theorem minor_eq (F : Matrix (Fin 2) (Fin n) ℂ) (c : Fin 2 ↪o Fin n) :
    minor F c = (energy (column F (c 0)) * energy (column F (c 1)) -
      bloch (column F (c 0)) ⬝ᵥ bloch (column F (c 1))) / 2 := by sorry

/-- In a Parseval frame the squared minors through column `i` sum to its squared length. -/
theorem sum_minors_through (F : Matrix (Fin 2) (Fin n) ℂ) (hF : F ∈ parseval ℂ 2 n) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, ‖F 0 i * F 1 j - F 1 i * F 0 j‖ ^ 2 = energy (column F i) := by sorry

/-! ### 2: disjoint caps on the unit sphere -/

/-- Caps of angular radii `ρ i ≤ π / 2` around unit vectors `u i` of `ℝ ^ 3` with angular distances at least
`ρ i + ρ j` have total area at most that of the sphere: `∑ 2 π (1 - cos (ρ i)) ≤ 4 π`. -/
theorem cap_packing {ι : Type*} (s : Finset ι) (u : ι → Fin 3 → ℝ) (ρ : ι → ℝ)
    (hu : ∀ i ∈ s, u i ⬝ᵥ u i = 1) (hρ : ∀ i ∈ s, 0 ≤ ρ i ∧ ρ i ≤ Real.pi / 2)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ i + ρ j ≤ Real.arccos (u i ⬝ᵥ u j)) :
    ∑ i ∈ s, (1 - Real.cos (ρ i)) ≤ 2 := by sorry

/-! ### 3: the bounds -/

/-- The average bound, from the sum of all squared minors. -/
theorem least_le_average (F : Matrix (Fin 2) (Fin n) ℂ) (hF : F ∈ parseval ℂ 2 n) :
    least F ≤ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by sorry

/-- The upper bound. -/
theorem least_le (F : Matrix (Fin 2) (Fin n) ℂ) (hF : F ∈ parseval ℂ 2 n) :
    least F ≤ 16 * ((n : ℝ) - 1) / (n : ℝ) ^ 4 := by sorry

/-- The lower bound, with all columns of the same length. -/
theorem exists_frame_ge (hn : 2 ≤ n) :
    ∃ F ∈ parseval ℂ 2 n, (∀ j, energy (column F j) = 2 / (n : ℝ)) ∧ 2 / (n : ℝ) ^ 3 ≤ least F := by sorry

/-- The supremum in `M` is a maximum. -/
theorem M_attained (hn : 2 ≤ n) : ∃ F ∈ parseval ℂ 2 n, least F = M n := by sorry

/-- **The order of `M n` is `n⁻³`.** -/
theorem M_bounds (hn : 2 ≤ n) :
    2 / (n : ℝ) ^ 3 ≤ M n ∧ M n ≤ 16 * ((n : ℝ) - 1) / (n : ℝ) ^ 4 := by sorry

/-! ### 4: frames with exact entries -/

/-- The upper bound is an equality at `n = 2`. -/
theorem M_two : M 2 = 1 ∧ 16 * ((2 : ℝ) - 1) / (2 : ℝ) ^ 4 = 1 := by sorry

/-- Four columns whose Bloch vectors point to the vertices of a regular tetrahedron. -/
noncomputable def tetraFrame : Matrix (Fin 2) (Fin 4) ℂ :=
  !![Complex.mk (√2 / 2) 0, Complex.mk (√6 / 6) 0, Complex.mk (√6 / 6) 0, Complex.mk (√6 / 6) 0;
     0, Complex.mk (√3 / 3) 0, Complex.mk (-(√3 / 6)) (1 / 2), Complex.mk (-(√3 / 6)) (-(1 / 2))]

theorem tetraFrame_spec :
    tetraFrame ∈ parseval ℂ 2 4 ∧ ∀ c : Fin 2 ↪o Fin 4, minor tetraFrame c = 1 / 6 := by sorry

end TwoRowOrder
