module
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Attainment of 1/49 by the seven-column Fourier frame

Rows 1, 2 and 4 of the seven-point Fourier matrix, scaled by 1/√7, give a Parseval frame
whose least squared three-column determinant equals 1/49. The supremum lower bound follows.
The upper bound M_C(3,7) ≤ 1/49 is OPEN. Only the lower bound is proved here.

The minor, sum and minimum use the column conventions of `Frames36.Statement` at v1.0.0.
-/
@[expose] public section
namespace Frames37
open Matrix

abbrev K := ZMod 7
noncomputable abbrev e : AddChar K ℂ := ZMod.stdAddChar
def idx (x : Fin 7) : K := x
def row : Fin 3 → K := ![1, 2, 4]
noncomputable def D : Matrix (Fin 3) (Fin 7) ℂ := fun i j => e (row i * idx j)
noncomputable def scale : ℂ := ((Real.sqrt 7 : ℂ)⁻¹)
noncomputable def F : Matrix (Fin 3) (Fin 7) ℂ := scale • D

abbrev Triple := Fin 7 × Fin 7 × Fin 7

/-- Increasing triples of distinct column indices. -/
def triples : Finset Triple :=
  Finset.univ.filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)

def columns (t : Triple) : Fin 3 → Fin 7 := ![t.1, t.2.1, t.2.2]

/-- The determinant of the three columns in the supplied order. -/
noncomputable def minor (G : Matrix (Fin 3) (Fin 7) ℂ) (a b c : Fin 7) : ℂ :=
  (G.submatrix id ![a, b, c]).det

/-- Squared modulus of a three-column determinant, in the Frames36 argument order. -/
noncomputable def N (G : Matrix (Fin 3) (Fin 7) ℂ) (a b c : Fin 7) : ℝ :=
  Complex.normSq (minor G a b c)

/-- Tuple interface used by the classification of the 35 minors. -/
noncomputable def tripleN (G : Matrix (Fin 3) (Fin 7) ℂ) (t : Triple) : ℝ :=
  Complex.normSq (G.submatrix id (columns t)).det

theorem tripleN_eq (G : Matrix (Fin 3) (Fin 7) ℂ) (t : Triple) :
    tripleN G t = N G t.1 t.2.1 t.2.2 := rfl

theorem triples_nonempty : triples.Nonempty := ⟨(0,1,2), by decide +kernel⟩

noncomputable def S (G : Matrix (Fin 3) (Fin 7) ℂ) : ℝ :=
  ∑ t ∈ triples, N G t.1 t.2.1 t.2.2

noncomputable def minN (G : Matrix (Fin 3) (Fin 7) ℂ) : ℝ :=
  triples.inf' triples_nonempty (fun t => N G t.1 t.2.1 t.2.2)

/-- Values of the minimum achieved by individual Parseval frames. -/
def achievedMinima : Set ℝ :=
  {m | ∃ G : Matrix (Fin 3) (Fin 7) ℂ, G * Gᴴ = 1 ∧ minN G = m}

noncomputable def MC37 : ℝ := sSup achievedMinima

namespace Statement

/-- The explicit Fourier witness is Parseval and attains the stated minimum. -/
def Attainment : Prop := F * Fᴴ = 1 ∧ minN F = 1 / 49

/-- Parseval normalization of the witness. -/
def Parseval : Prop := F * Fᴴ = 1

/-- A common lower bound for its increasing triples, in the Frames36 signature. -/
def AllGE : Prop := ∀ t ∈ triples, (1 : ℝ) / 49 ≤ N F t.1 t.2.1 t.2.2

/-- Normalization of the sum of its squared minors. -/
def SumOne : Prop := S F = 1

/-- The set in the supremum definition has an upper bound. -/
def Bounded : Prop := BddAbove achievedMinima

/-- The supremum of the achievable minimum values is at least 1/49. -/
def LowerBound : Prop := (1 : ℝ) / 49 ≤ MC37

end Statement
end Frames37
