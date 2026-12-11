module
public import RectangularCB.Determinant
public import Mathlib.Data.Complex.Basic

/-!
For complex matrices the determinant of the row Gram matrix is the sum of squared maximal minors.
-/

@[expose] public section
namespace RectangularCB
open Matrix
open scoped ComplexConjugate

/-- Complex corollary in the orientation and coercion convention of Frames36. -/
theorem sum_normSq {k : ℕ} {α : Type*} [Fintype α] [LinearOrder α]
    (F : Matrix (Fin k) α ℂ) :
    ((∑ s : ColSet k α, Complex.normSq (F.submatrix id (cols s)).det : ℝ) : ℂ) =
      (F * Fᴴ).det := by
  classical
  rw [det_mul]
  change Complex.ofRealHom (∑ s : ColSet k α, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  change ((Complex.normSq _ : ℝ) : ℂ) = _
  rw [← Complex.mul_conj]
  congr 1
  exact (Matrix.det_conjTranspose (F.submatrix id (cols s))).symm

theorem sum_normSq_parseval {k : ℕ} {α : Type*} [Fintype α] [LinearOrder α]
    (F : Matrix (Fin k) α ℂ) (hF : F * Fᴴ = 1) :
    ∑ s : ColSet k α, Complex.normSq (F.submatrix id (cols s)).det = 1 := by
  have h := sum_normSq F
  rw [hF, Matrix.det_one] at h
  exact_mod_cast h

end RectangularCB
