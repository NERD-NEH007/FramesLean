module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Complex.BigOperators
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Bounds.Basic

/-!
# Sharp moment theorem for complex Parseval frames with 3 rows and 8 columns

This file holds only the headline definitions and the statements of the headline
theorems (as `Prop`s).  Proofs live in other files of `SharpMoment38`;
`SharpMoment38.Axioms` pins each proved theorem against these statements.

* `qT Φ T = |det Φ_T|^2` for a 3-subset `T` of the columns of `Φ`;
* `moment2 Φ = ∑_{|T| = 3} q_T^2`;
* `IsParseval Φ` means `Φ Φ* = I`;
* `IsSIC v` means that `v₀, …, v₈ ∈ ℂ³` are unit vectors with `|⟨vᵢ, vⱼ⟩|² = 1/4` for `i ≠ j`;
* `IsWhitenedSICDeletion Φ` means that the columns of `Φ` are `A vₑ₍ⱼ₎` for a SIC `v`,
  an injection `e : Fin 8 ↪ Fin 9` (delete one vector, list the others in any order)
  and a matrix `A` (for a Parseval `Φ`, `A` is the whitening map up to a unitary).
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset

/-- The reading `q_T = |det Φ_T|²` of a 3-subset `T` of the columns (zero if `|T| ≠ 3`). -/
noncomputable def qT {n : ℕ} (Φ : Matrix (Fin 3) (Fin n) ℂ) (T : Finset (Fin n)) : ℝ :=
  if h : T.card = 3 then Complex.normSq (Φ.submatrix id (T.orderEmbOfFin h)).det else 0

/-- The second moment `∑_{|T| = 3} q_T²`. -/
noncomputable def moment2 {n : ℕ} (Φ : Matrix (Fin 3) (Fin n) ℂ) : ℝ :=
  ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 3, qT Φ T ^ 2

/-- `Φ` is a Parseval frame: `Φ Φ* = I`. -/
def IsParseval {n : ℕ} (Φ : Matrix (Fin 3) (Fin n) ℂ) : Prop := Φ * Φᴴ = 1

/-- A SIC in `ℂ³`: nine unit vectors with all pairwise overlaps `|⟨vᵢ, vⱼ⟩|² = 1/4`. -/
def IsSIC (v : Fin 9 → Fin 3 → ℂ) : Prop :=
  (∀ i, star (v i) ⬝ᵥ v i = 1) ∧
    ∀ i j, i ≠ j → Complex.normSq (star (v i) ⬝ᵥ v j) = 1 / 4

/-- The columns of `Φ` are the images under one `3 × 3` matrix `A` of eight of the
nine vectors of a SIC (a deletion of a SIC, followed by a linear map; for a Parseval
`Φ` the map is the whitening of the deletion, up to a unitary). -/
def IsWhitenedSICDeletion (Φ : Matrix (Fin 3) (Fin 8) ℂ) : Prop :=
  ∃ v : Fin 9 → Fin 3 → ℂ, IsSIC v ∧
    ∃ (e : Fin 8 ↪ Fin 9) (A : Matrix (Fin 3) (Fin 3) ℂ),
      ∀ j, (fun r => Φ r j) = A *ᵥ v (e j)

/-- Theorem 1, lower bound: every complex Parseval frame with 3 rows and 8 columns has
`∑_{|T| = 3} q_T² ≥ 1/48`. -/
def SharpMomentLowerBound : Prop :=
  ∀ Φ : Matrix (Fin 3) (Fin 8) ℂ, IsParseval Φ → (1 : ℝ) / 48 ≤ moment2 Φ

/-- Theorem 1, sharpness: `1/48` is the minimum of the second moment over complex
Parseval frames with 3 rows and 8 columns. -/
def SharpMomentMin : Prop :=
  IsLeast {m : ℝ | ∃ Φ : Matrix (Fin 3) (Fin 8) ℂ, IsParseval Φ ∧ moment2 Φ = m} (1 / 48)

/-- Theorem 1, equality case: a complex Parseval frame with 3 rows and 8 columns attains
`1/48` exactly when it is a whitened deletion of a SIC. -/
def SharpMomentEquality : Prop :=
  ∀ Φ : Matrix (Fin 3) (Fin 8) ℂ, IsParseval Φ →
    (moment2 Φ = 1 / 48 ↔ IsWhitenedSICDeletion Φ)

/-- Corollary at `n = 9`: the minimum of the second moment over complex Parseval frames
with 3 rows and 9 columns is `1/72`. -/
def MomentNineMin : Prop :=
  IsLeast {m : ℝ | ∃ Φ : Matrix (Fin 3) (Fin 9) ℂ, IsParseval Φ ∧ moment2 Φ = m} (1 / 72)

end SharpMoment38
