/-
Symmetry2n — headline definitions and statements for Theorem A of
"Symmetry orbits of optimal complex two-row Parseval frames" (E. Hendren, Dec 2026).

This file holds ONLY definitions and the statements (as `Prop`s) of the headline results.
Proofs live in the other files of `Symmetry2n`; `Audit.lean` pins every proof
to the statement below with `#check` / `type_of%` and prints its axioms.
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace Symmetry2n

open Matrix

/-- The `2 × 2` minor `det (f_i, f_j)` of the columns `i`, `j` of a complex `2 × n` matrix. -/
def minor2 {n : ℕ} (F : Matrix (Fin 2) (Fin n) ℂ) (i j : Fin n) : ℂ :=
  F 0 i * F 1 j - F 0 j * F 1 i

/-- `F` is a Parseval frame: `F F^* = I₂`. -/
def IsParseval {n : ℕ} (F : Matrix (Fin 2) (Fin n) ℂ) : Prop :=
  F * Fᴴ = 1

/-- `m(F) = min_{i<j} |det (f_i, f_j)|²`. -/
noncomputable def minMinorSq {n : ℕ} (F : Matrix (Fin 2) (Fin n) ℂ) : ℝ :=
  ⨅ p : {p : Fin n × Fin n // p.1 < p.2}, Complex.normSq (minor2 F p.1.1 p.1.2)

/-- `F` is a (global) maximizer: a Parseval frame with `m(F) = M_n = max_{FF^*=I} m`. -/
def IsMaximizer {n : ℕ} (F : Matrix (Fin 2) (Fin n) ℂ) : Prop :=
  IsParseval F ∧ ∀ F' : Matrix (Fin 2) (Fin n) ℂ, IsParseval F' → minMinorSq F' ≤ minMinorSq F

/-- Bloch vector of a nonzero vector `v = (α, β) ∈ ℂ²`:
`(2 Re(ᾱβ), 2 Im(ᾱβ), |α|² - |β|²) / (|α|² + |β|²)`, the point of `S²` that corresponds to
the complex line `ℂ v`. -/
noncomputable def blochVec (v : Fin 2 → ℂ) : Fin 3 → ℝ :=
  (Complex.normSq (v 0) + Complex.normSq (v 1))⁻¹ •
    ![2 * (starRingEnd ℂ (v 0) * v 1).re, 2 * (starRingEnd ℂ (v 0) * v 1).im,
      Complex.normSq (v 0) - Complex.normSq (v 1)]

/-- The Bloch directions of the nonzero columns of `F`. -/
def blochSet {n : ℕ} (F : Matrix (Fin 2) (Fin n) ℂ) : Set (Fin 3 → ℝ) :=
  {x | ∃ i : Fin n, (fun r => F r i) ≠ 0 ∧ x = blochVec (fun r => F r i)}

/-- The full group `G ⊂ O(3)` (reflections allowed) preserving the set of Bloch directions. -/
def symmetrySet {n : ℕ} (F : Matrix (Fin 2) (Fin n) ℂ) : Set (orthogonalGroup (Fin 3) ℝ) :=
  {A | (fun x => (A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) '' blochSet F = blochSet F}

/-- The set of site orbits: images of one Bloch direction under all of `G`. -/
def siteOrbits {n : ℕ} (F : Matrix (Fin 2) (Fin n) ℂ) : Set (Set (Fin 3 → ℝ)) :=
  {O | ∃ x ∈ blochSet F,
    O = {y | ∃ A ∈ symmetrySet F, y = (A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x}}

/-- **Theorem A, group bound.** For `n ≥ 3` every maximizer has `|G| ≤ 120`
(`encard`, so this also asserts that `G` is finite). -/
def TheoremA_GroupBound : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ F : Matrix (Fin 2) (Fin n) ℂ, IsMaximizer F →
    (symmetrySet F).encard ≤ 120

/-- **Theorem A, rotation orders.** For `n ≥ 3` no rotation in `G` has order at least twelve
(every rotation in `G` has finite order, and that order is `< 12`). -/
def TheoremA_NoLargeRotation : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ F : Matrix (Fin 2) (Fin n) ℂ, IsMaximizer F →
    ∀ A ∈ symmetrySet F, (A : Matrix (Fin 3) (Fin 3) ℝ).det = 1 →
      0 < orderOf A ∧ orderOf A < 12

/-- **Theorem A, orbit count.** For `n ≥ 3` every maximizer has `r ≥ ⌈n/120⌉` site orbits,
and `r ≤ n` (hence `r = Θ(n)`). -/
def TheoremA_OrbitBound : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ F : Matrix (Fin 2) (Fin n) ℂ, IsMaximizer F →
    ⌈(n : ℝ) / 120⌉₊ ≤ (siteOrbits F).ncard ∧ (siteOrbits F).ncard ≤ n

/-- Non-vacuity check (paper, §2 "Whitening": a maximizer exists by compactness). -/
def MaximizerExists : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ F : Matrix (Fin 2) (Fin n) ℂ, IsMaximizer F

end Symmetry2n
