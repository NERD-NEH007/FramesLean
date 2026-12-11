module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The pointwise five-sixths ceiling

Theorem B of *Erasure-robust Parseval frames: exact max–min minors and the optimality
of unbiased bases* (DOI 10.5281/zenodo.24987005) gives a bound for each Parseval frame.
The definitions below state the complex and real bounds and the supremum corollary.
The proof depends on the complex two-by-five base case.
-/
@[expose] public section
namespace FramesCeiling
open Matrix

/-- The minimum of squared determinants over increasing d-tuples of column indices.
The coordinate inclusion witnesses nonemptiness when d ≤ n. -/
noncomputable def minDet {𝕂 : Type*} [RCLike 𝕂] {d n : ℕ}
    (F : Matrix (Fin d) (Fin n) 𝕂) (h : d ≤ n) : ℝ := by
  classical
  letI := Fintype.ofFinite (Fin d ↪o Fin n)
  exact Finset.univ.inf' ⟨Fin.castLEOrderEmb h, Finset.mem_univ _⟩
    (fun c : Fin d ↪o Fin n => ‖(F.submatrix id c).det‖ ^ 2)

/-- A threshold reached by all minors of a single Parseval frame. -/
def FeasibleFloor (𝕂 : Type*) [RCLike 𝕂] (d n : ℕ) (t : ℝ) : Prop :=
  ∃ F : Matrix (Fin d) (Fin n) 𝕂, F * Fᴴ = 1 ∧
    ∀ c : Fin d ↪o Fin n, t ≤ ‖(F.submatrix id c).det‖ ^ 2

/-- Pointwise headline, in minimum form. -/
def Ceiling (𝕂 : Type*) [RCLike 𝕂] : Prop :=
  ∀ (d n : ℕ), 2 ≤ d → ∀ h : 2 ≤ n - d, 5 ≤ n →
    ∀ F : Matrix (Fin d) (Fin n) 𝕂, F * Fᴴ = 1 →
      (n.choose d : ℝ) * minDet F (by omega) ≤ (5 : ℝ) / 6

/-- Equivalent pointwise specification using a common lower threshold. -/
def FloorCeiling (𝕂 : Type*) [RCLike 𝕂] : Prop :=
  ∀ d n : ℕ, 2 ≤ d → 2 ≤ n - d → 5 ≤ n →
    ∀ t : ℝ, FeasibleFloor 𝕂 d n t → (n.choose d : ℝ) * t ≤ (5 : ℝ) / 6

/-- The complex and real statements. -/
def ComplexCeiling : Prop := Ceiling ℂ
def RealCeiling : Prop := Ceiling ℝ

def floors (𝕂 : Type*) [RCLike 𝕂] (d n : ℕ) : Set ℝ :=
  {t | FeasibleFloor 𝕂 d n t}

noncomputable def M (𝕂 : Type*) [RCLike 𝕂] (d n : ℕ) : ℝ := sSup (floors 𝕂 d n)
noncomputable def rho (𝕂 : Type*) [RCLike 𝕂] (d n : ℕ) : ℝ := (n.choose d : ℝ) * M 𝕂 d n

namespace Signatures

/-- A coordinate frame makes 0 a feasible floor. -/
def floors_nonempty (𝕂 : Type*) [RCLike 𝕂] : Prop :=
  ∀ d n : ℕ, d ≤ n → (floors 𝕂 d n).Nonempty

/-- Parseval normalization bounds the feasible floors above. -/
def floors_bddAbove (𝕂 : Type*) [RCLike 𝕂] : Prop :=
  ∀ d n : ℕ, d ≤ n → BddAbove (floors 𝕂 d n)

/-- The bridge between the two presentations of the pointwise theorem. -/
def pointwise_iff_floor (𝕂 : Type*) [RCLike 𝕂] : Prop := Ceiling 𝕂 ↔ FloorCeiling 𝕂

end Signatures

/-- Supremum conclusion of the corollary. -/
def SupCeiling (𝕂 : Type*) [RCLike 𝕂] : Prop :=
  ∀ d n : ℕ, 2 ≤ d → 2 ≤ n - d → 5 ≤ n → rho 𝕂 d n ≤ (5 : ℝ) / 6

/-- The corollary, with its pointwise and supremum hypotheses explicit. -/
def Signatures.sup_of_pointwise (𝕂 : Type*) [RCLike 𝕂] : Prop :=
  Ceiling 𝕂 → Signatures.floors_nonempty 𝕂 → Signatures.floors_bddAbove 𝕂 → SupCeiling 𝕂

end FramesCeiling
