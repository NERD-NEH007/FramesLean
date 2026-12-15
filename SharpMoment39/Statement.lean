module

public import SharpMoment38.Statement
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nine columns: the equality case; ten or more columns: the normalized moment exceeds 7/6

Statements only (as `Prop`s), reusing `SharpMoment38`'s definitions unchanged
(`qT`, `moment2`, `IsParseval`, `IsSIC`).  Proofs will live in other files of
`SharpMoment39`; `SharpMoment39.Axioms` will pin each proved theorem against these.

* `IsScaledSIC Φ`: the nine columns of `Φ` are `(1/√3) U vⱼ` for a SIC `v` in `ℂ³` and one
  unitary `U` (common to all columns).
* `Jnorm Φ = C(n,3) · ∑_{|T|=3} q_T²`.  For a Parseval frame `∑ q_T = 1` (Cauchy–Binet), so this
  is the second moment divided by its value `1/C(n,3)` at equal readings.  It equals `7/6` at the
  minimum for `n = 8` (`56/48`) and for `n = 9` (`84/72`).
-/

@[expose] public section

namespace SharpMoment39

open Matrix Finset SharpMoment38

/-- The columns of a `3 × 9` matrix are, up to one common unitary, `1/√3` times a SIC. -/
def IsScaledSIC (Φ : Matrix (Fin 3) (Fin 9) ℂ) : Prop :=
  ∃ v : Fin 9 → Fin 3 → ℂ, IsSIC v ∧
    ∃ U ∈ Matrix.unitaryGroup (Fin 3) ℂ,
      ∀ j, (fun r => Φ r j) = ((Real.sqrt 3 : ℂ)⁻¹) • (U *ᵥ v j)

/-- Q1, equality at `n = 9`: a complex Parseval frame with 3 rows and 9 columns attains the
minimum `1/72` of `∑ q_T²` exactly when its columns are `(1/√3)·(a SIC)` up to a common unitary. -/
def MomentNineEquality : Prop :=
  ∀ Φ : Matrix (Fin 3) (Fin 9) ℂ, IsParseval Φ →
    (moment2 Φ = 1 / 72 ↔ IsScaledSIC Φ)

/-- The normalized second moment `J(Φ) = C(n,3) · ∑_{|T|=3} q_T²`. -/
noncomputable def Jnorm {n : ℕ} (Φ : Matrix (Fin 3) (Fin n) ℂ) : ℝ :=
  (n.choose 3 : ℝ) * moment2 Φ

/-- Q2, ten or more columns: every complex Parseval frame with 3 rows and `n ≥ 10` columns has
`J(Φ) > 7/6`. -/
def MomentTenStrict : Prop :=
  ∀ n : ℕ, 10 ≤ n → ∀ Φ : Matrix (Fin 3) (Fin n) ℂ, IsParseval Φ → (7 : ℝ) / 6 < Jnorm Φ

end SharpMoment39
