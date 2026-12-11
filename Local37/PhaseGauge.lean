import Local37.Graph
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace Local37
open Matrix
local notation "A" => Frames37.F
local notation "B" => complement

/-- Multiplication by the phase conjugate(s)/s reflects the moving summand. -/
theorem phase_real (s : ℂ) (h : ∀ t : Circle,
    Complex.normSq (1+((t:ℂ)-1)*s) ≤ 1) : s.im = 0 := by
  by_cases hz : s = 0
  · simp [hz]
  let t : Circle := ⟨star s / s, by
    apply mem_sphere_zero_iff_norm.mpr
    simp [norm_ne_zero_iff.mpr hz]⟩
  have he : (t:ℂ)*s = star s := div_mul_cancel₀ _ hz
  have ha : 1+((t:ℂ)-1)*s = 1+star s-s := by rw [sub_mul,he,one_mul]; ring
  have hh := h t
  rw [ha,Complex.normSq_apply] at hh
  simp only [Complex.sub_re,Complex.add_re,Complex.one_re,Complex.sub_im,Complex.add_im,
    Complex.one_im,Complex.star_def,Complex.conj_re,Complex.conj_im] at hh
  nlinarith [sq_nonneg s.im]

noncomputable def phaseAt (k : Fin 7) (t : Circle) : Phases := fun j => if j=k then t else 1

private theorem rank_one (X : Frame) (k : Fin 7) (t : Circle) :
    phased X (phaseAt k t) * Aᴴ = X*Aᴴ +
      replicateCol Unit (fun i => ((t:ℂ)-1)*X i k) *
      replicateRow Unit (fun j => star (A j k)) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.add_apply,Matrix.conjTranspose_apply,
    Matrix.replicateCol_apply,Matrix.replicateRow_apply,Fintype.sum_unique]
  let f := fun l => X i l * star (A j l)
  have he (l) : phased X (phaseAt k t) i l * star (A j l) =
      f l + (if l=k then ((t:ℂ)-1)*X i k*star (A j k) else 0) := by
    by_cases hl : l=k
    · subst l; simp [f,phased,phaseAt]; ring
    · simp [f,phased,phaseAt,hl]
  simp_rw [he,Finset.sum_add_distrib]
  simp [f]

private theorem lemma_det (X : Frame) (k : Fin 7) (t : Circle)
    (h : IsUnit (X*Aᴴ).det) :
    (phased X (phaseAt k t)*Aᴴ).det =
      (X*Aᴴ).det * (1 + ((t:ℂ)-1)*(Aᴴ*(X*Aᴴ)⁻¹*X) k k) := by
  rw [rank_one,Matrix.det_add_replicateCol_mul_replicateRow h]
  congr 1
  rw [Matrix.det_unique]
  simp only [Matrix.add_apply,Matrix.one_apply_eq, Matrix.mul_apply,Matrix.replicateRow_apply,
    Matrix.replicateCol_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul, Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem horizontal_of_max (X : Frame) (C : Chart) (h : IsUnit (X*Aᴴ).det)
    (he : X = (X*Aᴴ)*(A+C*B))
    (hm : ∀ k t, Complex.normSq (phased X (phaseAt k t)*Aᴴ).det ≤ Complex.normSq (X*Aᴴ).det) :
    Horizontal C := by
  let L := X*Aᴴ
  have hx : L⁻¹*X = A+C*B := by
    calc L⁻¹*X = L⁻¹*(L*(A+C*B)) := congrArg (L⁻¹*·) he
         _ = _ := Matrix.nonsing_inv_mul_cancel_left _ _ h
  intro k
  have hr := phase_real ((Aᴴ*L⁻¹*X) k k) (by
    intro t
    have hh := hm k t
    rw [lemma_det X k t h, Complex.normSq_mul] at hh
    exact le_of_mul_le_mul_left (by simpa using hh : Complex.normSq L.det * _ ≤ Complex.normSq L.det * 1)
      (Complex.normSq_pos.mpr h.ne_zero))
  rw [Matrix.mul_assoc,hx, Matrix.mul_add, ← Matrix.mul_assoc Aᴴ C B,Matrix.add_apply,
    Complex.add_im] at hr
  have diag : ((Aᴴ*A) k k).im=0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self,Complex.im_sum,Complex.ofReal_im,Finset.sum_const_zero]
  linarith
end Local37
