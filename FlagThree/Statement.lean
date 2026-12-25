import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Order.Bounds.Basic

/-!
Extremal coordinates on the complex full flag variety of `ℂ ^ 3`.

A unitary `3 × 3` matrix `U` gives the flag `span (u₀) ⊂ span (u₀, u₁)` of its first columns. For a permutation `σ`
of `Fin 3` the extremal coordinate (for the weight `ρ`) is the product of the squared Plücker coordinates of the two
steps on the leading index sets of `σ`:

  `coord U σ = |U (σ 0) 0| ^ 2 * |U (σ 0) 0 * U (σ 1) 1 - U (σ 1) 0 * U (σ 0) 1| ^ 2`.

The problem is to maximize the least of the six coordinates over the unitary group. For unitary `U` the `2 × 2` minor
on the rows `σ 0, σ 1` of the first two columns has the modulus of the complementary entry `U (σ 2) 2`
(`minor_identity`), so `coord U σ = |U (σ 0) 0| ^ 2 * |U (σ 2) 2| ^ 2`, and the least coordinate is at most `1 / 9`
(`exists_le`). The Fourier matrix (`fourierMat`, rows `om ^ (i j) / √3`, `om = -1/2 + (√3/2) i`) and its complex conjugate
attain `1 / 9` at all six coordinates, so the value is exactly `1 / 9` (`value`). At every maximizer the first and the
last column are flat (`flat_of_max`), and the phases `w i = 3 * conj (U i 0) * U i 2` are a rotation of `(1, om, om ^ 2)`
or of `(1, om ^ 2, om)` (`phases_of_max`). Every coordinate is unchanged by phases on the rows and on the columns
(`torus_invariant`).

What this file does NOT contain: the flag variety as a quotient, or the statement that there are exactly two maximizing
flags modulo the torus (the file gives the two phase patterns, from which that follows by hand); weights other than
`ρ`; balance weights or a dual certificate; the real case; `ℂ ^ n` for `n ≥ 4`.
-/
namespace FlagThree
open Matrix

/-- `om = -1/2 + (√3/2) i`, a primitive cube root of unity. -/
noncomputable def om : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- The squared modulus of the entry `U i 0`: the Plücker coordinate of the line. -/
noncomputable def p1 (U : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) : ℝ := Complex.normSq (U i 0)

/-- The squared modulus of the minor on the rows `i, j` of the first two columns: the Plücker coordinate of the plane. -/
noncomputable def p2 (U : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) : ℝ :=
  Complex.normSq (U i 0 * U j 1 - U j 0 * U i 1)

/-- The extremal coordinate of the flag of `U` indexed by `σ`. -/
noncomputable def coord (U : Matrix (Fin 3) (Fin 3) ℂ) (σ : Equiv.Perm (Fin 3)) : ℝ :=
  p1 U (σ 0) * p2 U (σ 0) (σ 1)

/-- The Fourier matrix `(om ^ (i j)) / √3`. -/
noncomputable def fourierMat : Matrix (Fin 3) (Fin 3) ℂ :=
  (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) • !![1, 1, 1; 1, om, om ^ 2; 1, om ^ 2, om]

/-- The phase vector of `U`: `w i = 3 * conj (U i 0) * U i 2`. -/
noncomputable def phase (U : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) : ℂ := 3 * (starRingEnd ℂ) (U i 0) * U i 2

/-! ### 1: the reduction -/

/-- The complementary-minor identity for unitary matrices. -/
theorem minor_identity (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (σ : Equiv.Perm (Fin 3)) : p2 U (σ 0) (σ 1) = Complex.normSq (U (σ 2) 2) := by sorry

/-- Phases on the rows and on the columns change no coordinate. -/
theorem torus_invariant (U : Matrix (Fin 3) (Fin 3) ℂ) (d e : Fin 3 → ℂ) (hd : ∀ i, ‖d i‖ = 1)
    (he : ∀ j, ‖e j‖ = 1) (σ : Equiv.Perm (Fin 3)) :
    coord (Matrix.of fun i j => d i * U i j * e j) σ = coord U σ := by sorry

/-! ### 2: the bound and the value -/

theorem exists_le (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ unitaryGroup (Fin 3) ℂ) :
    ∃ σ : Equiv.Perm (Fin 3), coord U σ ≤ 1 / 9 := by sorry

theorem fourier_mem : fourierMat ∈ unitaryGroup (Fin 3) ℂ := by sorry

theorem fourier_coord (σ : Equiv.Perm (Fin 3)) : coord fourierMat σ = 1 / 9 := by sorry

theorem conj_fourier (σ : Equiv.Perm (Fin 3)) :
    fourierMat.map (starRingEnd ℂ) ∈ unitaryGroup (Fin 3) ℂ ∧ coord (fourierMat.map (starRingEnd ℂ)) σ = 1 / 9 := by sorry

/-- The largest least coordinate over the unitary group is `1 / 9`. -/
theorem value :
    IsGreatest {m : ℝ | ∃ U ∈ unitaryGroup (Fin 3) ℂ, ∀ σ : Equiv.Perm (Fin 3), m ≤ coord U σ} (1 / 9) := by sorry

/-! ### 3: the maximizers -/

/-- At a maximizer the first and the last column are flat. -/
theorem flat_of_max (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (hmax : ∀ σ : Equiv.Perm (Fin 3), 1 / 9 ≤ coord U σ) :
    ∀ i, Complex.normSq (U i 0) = 1 / 3 ∧ Complex.normSq (U i 2) = 1 / 3 := by sorry

/-- At a maximizer the phase vector is a rotation of `(1, om, om ^ 2)` or of `(1, om ^ 2, om)`. -/
theorem phases_of_max (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (hmax : ∀ σ : Equiv.Perm (Fin 3), 1 / 9 ≤ coord U σ) :
    ‖phase U 0‖ = 1 ∧
      ((phase U 1 = phase U 0 * om ∧ phase U 2 = phase U 0 * om ^ 2) ∨
        (phase U 1 = phase U 0 * om ^ 2 ∧ phase U 2 = phase U 0 * om)) := by sorry

end FlagThree
