import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Order.Bounds.Basic

/-!
Extremal coordinates on the real full flag variety of `ℝ ^ 3`.

An orthogonal `3 × 3` matrix `U` gives the flag `span (u₀) ⊂ span (u₀, u₁)` of its first columns. For a permutation
`σ` of `Fin 3` the extremal coordinate (for the weight `ρ`) is

  `coord U σ = U (σ 0) 0 ^ 2 * (U (σ 0) 0 * U (σ 1) 1 - U (σ 1) 0 * U (σ 0) 1) ^ 2`,

the product of the squared Plücker coordinates of the two steps on the leading index sets of `σ`. For orthogonal `U`
the `2 × 2` minor has the absolute value of the complementary entry `U (σ 2) 2` (`minor_identity`). The largest least
coordinate over the orthogonal group is `1 / 16` (`value`), smaller than the complex value `1 / 9`: with
`s i = U i 0 * U i 2` one has `s 0 + s 1 + s 2 = 0` and `∑ |s i| ≤ 1`, and the two coordinates on any pair of indices
multiply to `(s i * s j) ^ 2`. The matrix `witness` (columns `(1/2, 1/2, -1/√2)`, `(1/√2, -1/√2, 0)`,
`(1/2, 1/2, 1/√2)`) attains it. Every maximizer has squared first and last columns equal to one same permutation of
`(1/4, 1/4, 1/2)` (`eq_case`) and exactly two least coordinates (`max_two_ties`); for `witness` they are those of
`tieA = swap 1 2` and `tieB = swap 0 1 * swap 1 2` (`witness_ties`).

The product of the two tied coordinates, `coord U tieA * coord U tieB`, has largest value `1 / 16` over the orthogonal
group (`tie_product`), attained at `gapPoint`; so the geometric mean of the two tied coordinates reaches `1 / 4`,
four times the max-min value.

What this file does NOT contain: the flag variety as a quotient; balance weights, their uniqueness, or any duality
statement in those terms; weights other than `ρ`; the complex case; `ℝ ^ n` for `n ≥ 4`.
-/
namespace RealFlagThree
open Matrix

/-- The extremal coordinate of the flag of `U` indexed by `σ`. -/
def coord (U : Matrix (Fin 3) (Fin 3) ℝ) (σ : Equiv.Perm (Fin 3)) : ℝ :=
  U (σ 0) 0 ^ 2 * (U (σ 0) 0 * U (σ 1) 1 - U (σ 1) 0 * U (σ 0) 1) ^ 2

/-- A maximizer. -/
noncomputable def witness : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, (Real.sqrt 2)⁻¹, 1 / 2;
     1 / 2, -(Real.sqrt 2)⁻¹, 1 / 2;
     -(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹]

/-- The point where the product of the two tied coordinates is largest. -/
noncomputable def gapPoint : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹;
     (Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹;
     0, 1, 0]

/-- The tie `σ = (0, 2, 1)`: the coordinate `U 0 0 ^ 2 * U 1 2 ^ 2` for orthogonal `U`. -/
def tieA : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- The tie `σ = (1, 2, 0)`: the coordinate `U 1 0 ^ 2 * U 0 2 ^ 2` for orthogonal `U`. -/
def tieB : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-! ### 1: the reduction -/

/-- The complementary-minor identity for orthogonal matrices. -/
theorem minor_identity (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ orthogonalGroup (Fin 3) ℝ)
    (σ : Equiv.Perm (Fin 3)) :
    (U (σ 0) 0 * U (σ 1) 1 - U (σ 1) 0 * U (σ 0) 1) ^ 2 = U (σ 2) 2 ^ 2 := by sorry

/-! ### 2: the bound and the value -/

theorem exists_le (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ orthogonalGroup (Fin 3) ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), coord U σ ≤ 1 / 16 := by sorry

theorem witness_mem : witness ∈ orthogonalGroup (Fin 3) ℝ := by sorry

theorem witness_ties :
    (∀ σ : Equiv.Perm (Fin 3), 1 / 16 ≤ coord witness σ) ∧
      {σ : Equiv.Perm (Fin 3) | coord witness σ = 1 / 16} = {tieA, tieB} := by sorry

/-- The largest least coordinate over the orthogonal group is `1 / 16`. -/
theorem value :
    IsGreatest {m : ℝ | ∃ U ∈ orthogonalGroup (Fin 3) ℝ, ∀ σ : Equiv.Perm (Fin 3), m ≤ coord U σ} (1 / 16) := by
  sorry

/-! ### 3: the maximizers -/

/-- At a maximizer the squared first and last columns are one same permutation of `(1/4, 1/4, 1/2)`. -/
theorem eq_case (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ orthogonalGroup (Fin 3) ℝ)
    (hmax : ∀ σ : Equiv.Perm (Fin 3), 1 / 16 ≤ coord U σ) :
    ∃ k : Fin 3, U k 0 ^ 2 = 1 / 2 ∧ U k 2 ^ 2 = 1 / 2 ∧
      ∀ i, i ≠ k → U i 0 ^ 2 = 1 / 4 ∧ U i 2 ^ 2 = 1 / 4 := by sorry

/-- Every maximizer has exactly two least coordinates. -/
theorem max_two_ties (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ orthogonalGroup (Fin 3) ℝ)
    (hmax : ∀ σ : Equiv.Perm (Fin 3), 1 / 16 ≤ coord U σ) :
    {σ : Equiv.Perm (Fin 3) | coord U σ = 1 / 16}.ncard = 2 := by sorry

/-! ### 4: the product of the two tied coordinates -/

/-- `gapPoint` is orthogonal, and there the product of the two tied coordinates is `1 / 16`. -/
theorem gapPoint_mem :
    gapPoint ∈ orthogonalGroup (Fin 3) ℝ ∧ coord gapPoint tieA * coord gapPoint tieB = 1 / 16 := by sorry

/-- `coord U tieA * coord U tieB ≤ 1 / 16` on the orthogonal group, with equality at `gapPoint`. -/
theorem tie_product :
    IsGreatest {p : ℝ | ∃ U ∈ orthogonalGroup (Fin 3) ℝ, p = coord U tieA * coord U tieB} (1 / 16) := by sorry

end RealFlagThree
