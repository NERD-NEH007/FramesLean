import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Order.Bounds.Basic

/-!
Extremal coordinates of pure spinors: the flat pure spinor.

The spinor module of `Fin n` is modeled on the exterior algebra: a vector is a family `ψ : Finset (Fin n) → K` of
coordinates, one for each subset `T` (the coefficient of the basis vector `e_T`). The creation operator `create i`
(wedge with `e_i`) and the annihilation operator `annih i` (contraction) carry the usual signs
`(-1) ^ #{j ∈ T | j < i}`. With the standard Hermitian form (the `e_T` orthonormal), `create i` and `annih i` are
adjoint (`adjoint`); over `ℂ`, the compact spin group acts unitarily; over `ℝ` the quadratic form is the split one.
The half-spin module is the even part (`IsEven`, coordinates on even subsets only).

A spinor is *pure* (`IsPure`) when it is nonzero and is annihilated by `n` linearly independent elements
`∑ i, α i • annih i + β i • create i` of the `2 n`-dimensional span of the generators. By `annihilator_card_le` no
nonzero spinor has more, so `IsPure` says the annihilator has the largest possible dimension `n`: this is Chevalley's
definition, and the projectivized pure spinors form the spinor variety.

The *share* of an even subset `T` is `‖ψ T‖ ^ 2` divided by the sum over all even subsets. The shares sum to one over
the `2 ^ (n - 1)` even subsets, so some share is at most `1 / 2 ^ (n - 1)`. The flat vector `flat` (coordinate `1` on
every even subset, `0` on every odd one) is pure: for each `k` the operator `annih k - ∑ j, tour k j • create j`
annihilates it, where `tour` is the skew matrix with `1` above the diagonal. Hence the largest least share over the
even pure spinors is exactly `1 / 2 ^ (n - 1)`, over `ℝ` and over `ℂ` (`value`, for any `RCLike` field). For `n = 0`
the formula reads `1 / 2 ^ 0 = 1` (natural-number subtraction), which is correct: there is one even subset.

Conventions: `Finset (Fin n)` indexes the coordinates; `sgn T i = (-1) ^ #{j ∈ T | j < i}`; `(create i ψ) T` is
`sgn T i * ψ (T.erase i)` when `i ∈ T` and `0` otherwise; `(annih i ψ) T` is `sgn T i * ψ (insert i T)` when `i ∉ T`
and `0` otherwise.

What this file does NOT contain: the spin group or its action; the identification of `IsPure` with the orbit of the
vacuum, or with the isotropic Grassmannian; the Pfaffian formula for the coordinates of a pure spinor; the
normalization of other models (a weight basis with `‖e_T‖ ^ 2 = c ^ |T|`); uniqueness of the maximizer; any statement
about Grassmannians or frames.
-/
namespace SpinorValue
open Finset

variable {K : Type*} [Field K] {n : ℕ}

/-- The sign `(-1) ^ #{j ∈ T | j < i}`. -/
def sgn (T : Finset (Fin n)) (i : Fin n) : K := (-1) ^ (T.filter (· < i)).card

/-- Creation: wedge with `e_i` on the left. -/
def create (i : Fin n) (ψ : Finset (Fin n) → K) : Finset (Fin n) → K :=
  fun T => if i ∈ T then sgn T i * ψ (T.erase i) else 0

/-- Annihilation: contraction with `e_i`. -/
def annih (i : Fin n) (ψ : Finset (Fin n) → K) : Finset (Fin n) → K :=
  fun T => if i ∈ T then 0 else sgn T i * ψ (insert i T)

/-- The element `∑ i, α i • annih i + β i • create i` of the span of the generators, applied to `ψ`. -/
def act (α β : Fin n → K) (ψ : Finset (Fin n) → K) : Finset (Fin n) → K :=
  ∑ i, (α i • annih i ψ + β i • create i ψ)

/-- The spinor lies in the even half: its coordinates on odd subsets vanish. -/
def IsEven (ψ : Finset (Fin n) → K) : Prop := ∀ T : Finset (Fin n), ¬ Even T.card → ψ T = 0

/-- Pure: nonzero, and annihilated by `n` linearly independent elements of the span of the generators. -/
def IsPure (ψ : Finset (Fin n) → K) : Prop :=
  ψ ≠ 0 ∧ ∃ v : Fin n → (Fin n → K) × (Fin n → K),
    LinearIndependent K v ∧ ∀ k, act (v k).1 (v k).2 ψ = 0

/-- The even subsets of `Fin n`. -/
def evens (n : ℕ) : Finset (Finset (Fin n)) := univ.filter (fun T => Even T.card)

/-- The flat vector: `1` on every even subset, `0` on every odd one. -/
def flat : Finset (Fin n) → K := fun T => if Even T.card then 1 else 0

/-- The skew matrix of the transitive tournament: `1` above the diagonal, `-1` below, `0` on it. -/
def tour (k j : Fin n) : K := if k < j then 1 else if j < k then -1 else 0

/-- The share of the subset `T`. -/
noncomputable def share {𝕂 : Type*} [RCLike 𝕂] (ψ : Finset (Fin n) → 𝕂) (T : Finset (Fin n)) : ℝ :=
  ‖ψ T‖ ^ 2 / ∑ S ∈ evens n, ‖ψ S‖ ^ 2

/-! ### 1: the operators -/

/-- The canonical anticommutation relations. -/
theorem car (i j : Fin n) (ψ : Finset (Fin n) → K) :
    create i (create j ψ) + create j (create i ψ) = 0 ∧
      annih i (annih j ψ) + annih j (annih i ψ) = 0 ∧
      annih i (create j ψ) + create j (annih i ψ) = if i = j then ψ else 0 := by sorry

/-- `annih i` is the transpose of `create i` for the bilinear form `∑ T, φ T * ψ T`. -/
theorem adjoint (i : Fin n) (φ ψ : Finset (Fin n) → K) :
    ∑ T, φ T * annih i ψ T = ∑ T, create i φ T * ψ T := by sorry

/-- Two elements of the span anticommute to the split quadratic form times the identity. -/
theorem act_anticomm (α β α' β' : Fin n → K) (ψ : Finset (Fin n) → K) :
    act α β (act α' β' ψ) + act α' β' (act α β ψ) = (∑ i, (α i * β' i + β i * α' i)) • ψ := by sorry

/-- A nonzero spinor has at most `n` linearly independent annihilators in the span of the generators. -/
theorem annihilator_card_le {m : ℕ} (ψ : Finset (Fin n) → K) (hψ : ψ ≠ 0)
    (v : Fin m → (Fin n → K) × (Fin n → K)) (hv : LinearIndependent K v)
    (hann : ∀ k, act (v k).1 (v k).2 ψ = 0) : m ≤ n := by sorry

/-! ### 2: the flat pure spinor -/

theorem flat_isEven : IsEven (flat : Finset (Fin n) → K) := by sorry

/-- The key identity: `annih k flat = ∑ j, tour k j • create j flat`. -/
theorem flat_annih (k : Fin n) :
    annih k (flat : Finset (Fin n) → K) = ∑ j, (tour k j : K) • create j (flat : Finset (Fin n) → K) := by sorry

theorem flat_pure : IsPure (flat : Finset (Fin n) → K) := by sorry

/-! ### 3: shares -/

theorem card_evens (n : ℕ) : (evens n).card = 2 ^ (n - 1) := by sorry

theorem share_sum {𝕂 : Type*} [RCLike 𝕂] (ψ : Finset (Fin n) → 𝕂) (hev : IsEven ψ) (h0 : ψ ≠ 0) :
    ∑ T ∈ evens n, share ψ T = 1 := by sorry

/-- The trivial bound. It needs no hypothesis: if the even part is zero, every share is `0`. -/
theorem exists_share_le {𝕂 : Type*} [RCLike 𝕂] (ψ : Finset (Fin n) → 𝕂) :
    ∃ T ∈ evens n, share ψ T ≤ 1 / 2 ^ (n - 1) := by sorry

theorem flat_share {𝕂 : Type*} [RCLike 𝕂] (T : Finset (Fin n)) (hT : T ∈ evens n) :
    share (flat : Finset (Fin n) → 𝕂) T = 1 / 2 ^ (n - 1) := by sorry

/-! ### 4: the value -/

/-- The largest least share over the even pure spinors is `1 / 2 ^ (n - 1)`, attained by `flat`. -/
theorem value {𝕂 : Type*} [RCLike 𝕂] (n : ℕ) :
    IsGreatest {m : ℝ | ∃ ψ : Finset (Fin n) → 𝕂, IsPure ψ ∧ IsEven ψ ∧ ∀ T ∈ evens n, m ≤ share ψ T}
      (1 / 2 ^ (n - 1)) := by sorry

end SpinorValue
