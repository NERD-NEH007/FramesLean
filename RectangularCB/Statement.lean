module
public import RectangularCB.Index
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Complex.Basic

/-!
# Rectangular Cauchy–Binet

The determinant of a product is a sum over column sets of the product of the two
corresponding maximal minors. Taking the conjugate transpose as the right factor
gives the complex squared-minor identity.
-/
@[expose] public section
namespace RectangularCB.Statement
open Matrix

def DetMul (k : ℕ) (α R : Type*) [Fintype α] [LinearOrder α] [CommRing R] : Prop :=
  ∀ (A : Matrix (Fin k) α R) (B : Matrix α (Fin k) R),
    (A * B).det = ∑ s : ColSet k α, (A.submatrix id (cols s)).det *
      (B.submatrix (cols s) id).det

def SumNormSq (k : ℕ) (α : Type*) [Fintype α] [LinearOrder α] : Prop :=
  ∀ F : Matrix (Fin k) α ℂ,
    ((∑ s : ColSet k α, Complex.normSq (F.submatrix id (cols s)).det : ℝ) : ℂ) = (F * Fᴴ).det

def ParsevalSum (k : ℕ) (α : Type*) [Fintype α] [LinearOrder α] : Prop :=
  ∀ F : Matrix (Fin k) α ℂ, F * Fᴴ = 1 →
    ∑ s : ColSet k α, Complex.normSq (F.submatrix id (cols s)).det = 1

end RectangularCB.Statement
