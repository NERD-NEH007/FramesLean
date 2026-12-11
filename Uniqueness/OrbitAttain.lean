import Uniqueness.Orbit
import Frames36.Release
import FramesTau.Release2

namespace Uniqueness
open Matrix Frames36 FramesTau
private abbrev Triple := Fin 6 × Fin 6 × Fin 6
private def cols (t : Triple) : Fin 3 → Fin 6 := ![t.1,t.2.1,t.2.2]

private theorem sorted : ∀ (a b c : Fin 6), a≠b → a≠c → b≠c →
    ∃ t ∈ triples, ∃ p : Equiv.Perm (Fin 3), ![a,b,c] = cols t ∘ p := by
  intro a b c hab hac hbc
  let build (u v w : Fin 6) (h1 : u < v) (h2 : v < w) :
      (u,v,w) ∈ triples := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,h2⟩
  rcases lt_or_gt_of_ne hab with h₁|h₁ <;> rcases lt_or_gt_of_ne hac with h₂|h₂ <;>
    rcases lt_or_gt_of_ne hbc with h₃|h₃
  · refine ⟨(a,b,c), build _ _ _ (by omega) (by omega), (Equiv.refl _).trans (Equiv.refl _), ?_⟩
    funext i; fin_cases i <;> rfl
  · refine ⟨(a,c,b), build _ _ _ (by omega) (by omega), (Equiv.refl _).trans (Equiv.swap (1 : Fin 3) 2), ?_⟩
    funext i; fin_cases i <;> rfl
  · omega
  · refine ⟨(c,a,b), build _ _ _ (by omega) (by omega), (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (0 : Fin 3) 2), ?_⟩
    funext i; fin_cases i <;> rfl
  · refine ⟨(b,a,c), build _ _ _ (by omega) (by omega), (Equiv.refl _).trans (Equiv.swap (0 : Fin 3) 1), ?_⟩
    funext i; fin_cases i <;> rfl
  · omega
  · refine ⟨(b,c,a), build _ _ _ (by omega) (by omega), (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2), ?_⟩
    funext i; fin_cases i <;> rfl
  · refine ⟨(c,b,a), build _ _ _ (by omega) (by omega), (Equiv.refl _).trans (Equiv.swap (0 : Fin 3) 2), ?_⟩
    funext i; fin_cases i <;> rfl

theorem orbit_attains {F : Frame} (h : TwoMUB F) :
    F*Fᴴ=1 ∧ minN F = 1/24 ∧ TauFloor F := by
  obtain ⟨U,σ,z,hz,he⟩ := h
  let V : Matrix (Fin 3) (Fin 3) ℂ := U
  have hv : V*Vᴴ=1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hm : F = (V*F0).submatrix id σ * diagonal z := by ext i j; simpa using he i j
  have hp : diagonal z * (diagonal z)ᴴ=1 := by
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases e : i=j
    · subst j; simp [Complex.mul_conj,hz]
    · simp [e]
  have gram : F*Fᴴ=1 := by
    rw [hm,Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal z),hp,Matrix.one_mul,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,Matrix.conjTranspose_mul]
    calc V*F0*(F0ᴴ*Vᴴ) = V*(F0*F0ᴴ)*Vᴴ := by simp only [Matrix.mul_assoc]
         _ = 1 := by rw [Frames36.Release.F0_parseval,Matrix.mul_one,hv]
  refine ⟨gram,le_antisymm (Frames36.Release.MC36.1 F gram) ?_,?_⟩
  · apply Finset.le_inf'
    intro t ht
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp ht
    obtain ⟨u,hu,p,hc⟩ := sorted (σ t.1) (σ t.2.1) (σ t.2.2)
      (σ.injective.ne ha.ne) (σ.injective.ne (lt_trans ha hb).ne) (σ.injective.ne hb.ne)
    have he' : F.submatrix id (cols t) = V*((F0.submatrix id (cols u)).submatrix id p) *
        diagonal (fun i => z (cols t i)) := by
      ext i j
      have hj : σ (cols t j) = cols u (p j) := by
        rw [← Function.comp_apply (f := cols u),← hc]; fin_cases j <;> rfl
      rw [Matrix.mul_diagonal]
      simp only [Matrix.submatrix_apply,id_eq,he,hj,Matrix.mul_apply]
      rfl
    have hd := congrArg Matrix.det hv
    rw [Matrix.det_mul,Matrix.det_conjTranspose,Complex.star_def,Complex.mul_conj,Matrix.det_one] at hd
    have hd' : Complex.normSq V.det=1 := by exact_mod_cast hd
    change 1/24 ≤ Complex.normSq (F.submatrix id (cols t)).det
    rw [he',Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_permute',
      Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_mul,hd',map_prod]
    have hh := Frames36.Release.F0_ge u hu
    change 1/24 ≤ Complex.normSq (F0.submatrix id (cols u)).det at hh
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h|h <;> simpa [hz,h] using hh
  · intro t ht v
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp ht
    obtain ⟨u,hu,p,hc⟩ := sorted (σ t.1) (σ t.2.1) (σ t.2.2)
      (σ.injective.ne ha.ne) (σ.injective.ne (lt_trans ha hb).ne) (σ.injective.ne hb.ne)
    let w := Vᴴ *ᵥ v
    have hw : nsq w = nsq v := by
      rw [← dot_self_re, ← dot_self_re v]
      change (star (Vᴴ *ᵥ v) ⬝ᵥ (Vᴴ *ᵥ v)).re = _
      rw [star_mulVec, Matrix.conjTranspose_conjTranspose, ← dotProduct_mulVec,
        Matrix.mulVec_mulVec,hv,Matrix.one_mulVec]
    let f := fun j => Complex.normSq ((F0ᴴ *ᵥ w) j)
    have adj (j) : Complex.normSq ((Fᴴ *ᵥ v) j) = f (σ j) := by
      have e : Fᴴ *ᵥ v = (diagonal z)ᴴ *ᵥ (((V*F0)ᴴ.submatrix σ id) *ᵥ v) := by
        rw [hm, Matrix.conjTranspose_mul,Matrix.conjTranspose_submatrix,Matrix.mulVec_mulVec]
      rw [e,Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal, Complex.normSq_mul]
      simp only [Pi.star_apply,Complex.normSq_eq_norm_sq, norm_star] at *
      change _ * ‖((V*F0)ᴴ *ᵥ v) (σ j)‖^2 = _
      rw [hz,one_mul,Matrix.conjTranspose_mul,← Matrix.mulVec_mulVec]
      simp [f,w,Complex.normSq_eq_norm_sq]
    have sumEq := Equiv.sum_comp p (fun j => f (cols u j))
    have ee (j) : σ (cols t j) = cols u (p j) := by
      rw [← Function.comp_apply (f := cols u),← hc]; fin_cases j <;> rfl
    have shifted : (∑ j, Complex.normSq ((Fᴴ *ᵥ v) (cols t j))) = ∑ j, f (cols u j) := by
      simpa only [adj,ee] using (show (∑ j, f (cols u (p j))) = _ from sumEq)
    have floor := FramesTau.Release2.F0_tau u hu w
    change tstar * nsq w ≤ qf F0 u.1 u.2.1 u.2.2 w at floor
    rw [hw] at floor
    simp only [Fin.sum_univ_three] at shifted
    change qf F t.1 t.2.1 t.2.2 v = qf F0 u.1 u.2.1 u.2.2 w at shifted
    rw [shifted]; exact floor
end Uniqueness
