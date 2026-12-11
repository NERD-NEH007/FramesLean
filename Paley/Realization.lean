import Paley.Projection

namespace Paley
open Matrix
noncomputable section
theorem realization : ∃ F : Matrix (Fin 4) (Fin 8) ℂ, F*Fᴴ=1 ∧ Fᴴ*F=gram := by
  classical
  let ev := hermitian.eigenvalues
  let U : Matrix (Fin 8) (Fin 8) ℂ := hermitian.eigenvectorUnitary
  let D := diagonal (fun i => (ev i:ℂ))
  have hu : Uᴴ*U=1 := Unitary.coe_star_mul_self hermitian.eigenvectorUnitary
  have hspec : gram=U*D*Uᴴ := hermitian.spectral_theorem
  have hd : D*D=D := by
    let a := Unitary.conjStarAlgAut ℂ _ (star hermitian.eigenvectorUnitary)
    have he : a gram=D := hermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [← he,← map_mul,idempotent]
  have split (i) : ev i=0 ∨ ev i=1 := by
    have h := congrFun (congrFun hd i) i
    simp only [D,diagonal_mul_diagonal,diagonal_apply_eq] at h
    have h' : ev i*ev i=ev i := by exact_mod_cast h
    exact mul_eq_zero.mp (show ev i*(ev i-1)=0 by nlinarith) |>.imp_right sub_eq_zero.mp
  let T := Finset.univ.filter (fun i => ev i=1)
  have ind (i) : (ev i:ℂ) = if i ∈ T then 1 else 0 := by rcases split i with h|h <;> simp [T,h]
  have card : T.card=4 := by
    have ht := hermitian.trace_eq_sum_eigenvalues
    rw [gram_trace] at ht
    change (4:ℂ)=∑ i, (ev i:ℂ) at ht
    simp_rw [ind] at ht
    simp at ht
    exact_mod_cast ht.symm
  let e : Fin 4 ≃ ↥T := Fintype.equivOfCardEq (by simp [card])
  let R : Matrix (Fin 4) (Fin 8) ℂ := fun a j => if (e a).1=j then 1 else 0
  have rr : R*Rᴴ=1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    simp [R]
  have rd : Rᴴ*R=D := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ a : Fin 4, star (if (e a).1=i then (1:ℂ) else 0) *
      (if (e a).1=j then 1 else 0)) = _
    rw [← e.symm.sum_comp]
    simp only [e.apply_symm_apply,apply_ite (star : ℂ→ℂ),star_one,star_zero,ite_mul,one_mul,zero_mul]
    by_cases h : i=j
    · subst j
      rw [show D i i=(if i∈T then 1 else 0) from (diagonal_apply_eq _ _).trans (ind i)]
      by_cases hi : i ∈ T
      · rw [if_pos hi,Finset.sum_eq_single (⟨i,hi⟩ : ↥T)]
        · simp
        · intro a _ ha
          simp [show a.val ≠ i from fun he => ha (Subtype.ext he)]
        · simp
      · rw [if_neg hi]
        apply Finset.sum_eq_zero
        intro a _
        simp [show a.val ≠ i from fun he => hi (he ▸ a.property)]
    · rw [show D i j=0 from diagonal_apply_ne _ h]
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : a.val=i <;> simp [ha,h]
  refine ⟨R*Uᴴ,?_,?_⟩
  · rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc R,hu,Matrix.mul_one,rr]
  · rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc Rᴴ,rd,← Matrix.mul_assoc,← hspec]

theorem paley_distribution : ∃ F : Matrix (Fin 4) (Fin 8) ℂ,
    F*Fᴴ=1 ∧ Fᴴ*F=gram ∧ counts F (1/98)=42 ∧ counts F (1/49)=28 ∧ quads.card=70 := by
  obtain ⟨F,h,hg⟩ := realization
  exact ⟨F,h,hg,distribution F hg⟩
end
end Paley
