module
public import Frames37.Attainment

/-!
Boundedness of the achievable minima and Fourier attainment imply the supremum lower bound.
-/

@[expose] public section
namespace Frames37
open Matrix
open scoped ComplexConjugate

private theorem entry_le_one {G : Matrix (Fin 3) (Fin 7) ℂ} (hG : G * Gᴴ = 1)
    (i : Fin 3) (j : Fin 7) : ‖G i j‖ ≤ 1 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M i i).re) hG
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] at h
  have hj := Finset.single_le_sum (f := fun k => Complex.normSq (G i k))
    (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
  rw [h, Complex.normSq_eq_norm_sq] at hj
  nlinarith [norm_nonneg (G i j)]

private theorem det_bound (M : Matrix (Fin 3) (Fin 3) ℂ) (h : ∀ i j, ‖M i j‖ ≤ 1) :
    ‖M.det‖ ≤ Fintype.card (Equiv.Perm (Fin 3)) := by
  rw [Matrix.det_apply]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin 3), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      rw [norm_units_zsmul, norm_prod]
      exact Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => h _ _)
    _ = _ := by simp

/-- The finite determinant bound from the Fourier attainment proof bounds every achievable minimum. -/
theorem MC37_bddAbove : BddAbove achievedMinima := by
  refine ⟨(Fintype.card (Equiv.Perm (Fin 3)) : ℝ)^2, ?_⟩
  rintro m ⟨G,hG,rfl⟩
  have ht : ((0,1,2) : Triple) ∈ triples := by decide +kernel
  apply (Finset.inf'_le _ ht).trans
  change tripleN G (0,1,2) ≤ _
  rw [tripleN, Complex.normSq_eq_norm_sq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact det_bound _ (fun i j => entry_le_one hG i _)

/-- The attained minimum is a member of the set defining the supremum. -/
theorem MC37_nonempty : achievedMinima.Nonempty := ⟨1/49, F, attainment⟩

/-- Supremum corollary of the Fourier attainment theorem. -/
theorem MC37_lower : (1 : ℝ) / 49 ≤ MC37 :=
  le_csSup MC37_bddAbove (show (1 : ℝ)/49 ∈ achievedMinima from ⟨F, attainment⟩)

end Frames37
