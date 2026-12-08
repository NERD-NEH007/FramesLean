/-
Frames36.Cauchy: Cauchy-Binet for 3 x 6 by direct expansion (an identity of polynomials over any commutative ring),
then `cauchyBinet_proof` and `MC36_proof` with the pinned types (checked by rfl at the end).
-/
import Frames36.MinorBound
import Frames36.Attain

namespace Frames36

open Matrix

/-- The 3 x 3 minor of `g` on the columns `a, b, c`. -/
def D3 {R : Type*} [CommRing R] (g : Fin 3 → Fin 6 → R) (a b c : Fin 6) : R :=
  (Matrix.of fun r s : Fin 3 => g r (![a, b, c] s)).det

set_option maxHeartbeats 20000000 in
theorem cb_poly {R : Type*} [CommRing R] (g h : Fin 3 → Fin 6 → R) :
    (Matrix.of fun i j : Fin 3 => ∑ k : Fin 6, g i k * h j k).det =
      D3 g 0 1 2 * D3 h 0 1 2 +
      D3 g 0 1 3 * D3 h 0 1 3 +
      D3 g 0 1 4 * D3 h 0 1 4 +
      D3 g 0 1 5 * D3 h 0 1 5 +
      D3 g 0 2 3 * D3 h 0 2 3 +
      D3 g 0 2 4 * D3 h 0 2 4 +
      D3 g 0 2 5 * D3 h 0 2 5 +
      D3 g 0 3 4 * D3 h 0 3 4 +
      D3 g 0 3 5 * D3 h 0 3 5 +
      D3 g 0 4 5 * D3 h 0 4 5 +
      D3 g 1 2 3 * D3 h 1 2 3 +
      D3 g 1 2 4 * D3 h 1 2 4 +
      D3 g 1 2 5 * D3 h 1 2 5 +
      D3 g 1 3 4 * D3 h 1 3 4 +
      D3 g 1 3 5 * D3 h 1 3 5 +
      D3 g 1 4 5 * D3 h 1 4 5 +
      D3 g 2 3 4 * D3 h 2 3 4 +
      D3 g 2 3 5 * D3 h 2 3 5 +
      D3 g 2 4 5 * D3 h 2 4 5 +
      D3 g 3 4 5 * D3 h 3 4 5 := by
  simp only [D3, Matrix.det_fin_three, Matrix.of_apply, Fin.sum_univ_six, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem N_cast (G : Matrix (Fin 3) (Fin 6) ℂ) (a b c : Fin 6) :
    ((N G a b c : ℝ) : ℂ) = D3 (fun i j => G i j) a b c * D3 (fun i j => star (G i j)) a b c := by
  unfold N
  rw [← Complex.mul_conj]
  congr 1
  exact (RingHom.map_det (starRingEnd ℂ) (G.submatrix id ![a, b, c])).trans rfl

theorem cauchyBinet_proof (G : Matrix (Fin 3) (Fin 6) ℂ) : ((S G : ℝ) : ℂ) = (G * Gᴴ).det := by
  have hG : G * Gᴴ = Matrix.of fun i j : Fin 3 => ∑ k : Fin 6, G i k * star (G j k) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hG, S_expand]
  push_cast
  simp only [N_cast]
  exact (cb_poly (fun i j => G i j) (fun i j => star (G i j))).symm

theorem MC36_proof :
    (∀ F : Matrix (Fin 3) (Fin 6) ℂ, F * Fᴴ = 1 → minN F ≤ 1 / 24) ∧
    F0 * F0ᴴ = 1 ∧ minN F0 = 1 / 24 := by
  have up : ∀ F : Matrix (Fin 3) (Fin 6) ℂ, F * Fᴴ = 1 → minN F ≤ 1 / 24 := by
    intro F hF
    have h1 : S F = 1 := by
      have h := cauchyBinet_proof F
      rw [hF, Matrix.det_one] at h
      exact_mod_cast h
    have hA := minor_bound_proof F (minN F) (fun _ ht => Finset.inf'_le _ ht)
    linarith
  refine ⟨up, F0_parseval_proof, le_antisymm (up F0 F0_parseval_proof) ?_⟩
  exact Finset.le_inf' _ _ (fun t ht => F0_ge_proof t ht)

example : (type_of% @cauchyBinet_proof) = (type_of% @cauchyBinet) := rfl
example : (type_of% @MC36_proof) = (type_of% @MC36) := rfl

end Frames36
