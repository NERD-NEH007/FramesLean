module
public import FramesCeiling.Completion
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fintype

/-! Complementary square blocks of a unitary have equal squared determinant norms. -/
public section
namespace CeilingProof
open Matrix

theorem complementary_blocks {d e} (U : Mat (d+e) (d+e)) (hU : U * Uᴴ = 1) :
    ‖(U.submatrix (Fin.castAdd e) (Fin.castAdd e)).det‖^2 =
    ‖(U.submatrix (Fin.natAdd d) (Fin.natAdd d)).det‖^2 := by
  let l := @Fin.castAdd d e
  let r := @Fin.natAdd e d
  let A := U.submatrix l l
  let B := U.submatrix l r
  let D := U.submatrix r r
  have h₁ : A * Aᴴ = 1 - B * Bᴴ := by
    ext i j
    have h := congrArg (fun V : Mat (d+e) (d+e) => V (l i) (l j)) hU
    change (∑ k, U (l i) k * star (U (l j) k)) = (1 : Mat (d+e) (d+e)) (l i) (l j) at h
    rw [Fin.sum_univ_add] at h
    change (∑ k, U (l i) (l k) * star (U (l j) (l k))) =
      (if i=j then 1 else 0) - ∑ k, U (l i) (r k) * star (U (l j) (r k))
    simpa only [one_apply, (Fin.castAdd_injective d e).eq_iff, l] using eq_sub_of_add_eq h
  have h₂ : Dᴴ * D = 1 - Bᴴ * B := by
    ext i j
    have h := congrArg (fun V : Mat (d+e) (d+e) => V (r i) (r j)) (mul_eq_one_comm.mp hU)
    change (∑ k, star (U k (r i)) * U k (r j)) = (1 : Mat (d+e) (d+e)) (r i) (r j) at h
    rw [Fin.sum_univ_add] at h
    change (∑ k, star (U (r k) (r i)) * U (r k) (r j)) =
      (if i=j then 1 else 0) - ∑ k, star (U (l k) (r i)) * U (l k) (r j)
    simpa only [one_apply, Fin.natAdd_inj, r] using eq_sub_of_add_eq' h
  change ‖A.det‖^2 = ‖D.det‖^2
  have he : (A * Aᴴ).det = (Dᴴ * D).det := by
    rw [h₁,h₂,Matrix.det_one_sub_mul_comm]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_conjTranspose,
    mul_comm _ D.det, Complex.star_def, Complex.mul_conj, Complex.mul_conj] at he
  simpa only [Complex.sq_norm, Complex.ofReal_re] using congrArg Complex.re he

theorem complementary_frame {d e} (F : Mat d (d+e)) (hF : F * Fᴴ = 1) :
    ∃ G : Mat e (d+e), G * Gᴴ = 1 ∧
      ∀ c : Fin e ↪ Fin (d+e), ∃ s : Fin d ↪ Fin (d+e),
        Set.range s = (Set.range c)ᶜ ∧ minorSq G c = minorSq F s := by
  classical
  let l : Fin d ↪ Fin (d+e) := ⟨Fin.castAdd e, Fin.castAdd_injective d e⟩
  let r : Fin e ↪ Fin (d+e) := ⟨Fin.natAdd d, Fin.natAdd_injective e d⟩
  obtain ⟨U,hU,h⟩ := complete_rows F hF l
  let G := U.submatrix r id
  refine ⟨G,?_,?_⟩
  · ext i j
    change (U * Uᴴ) (r i) (r j) = _
    rw [hU]
    simp only [Matrix.one_apply, r.injective.eq_iff]
  · intro c
    obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair r c r.injective c.injective
    let V := U.submatrix id p
    have hv : V * Vᴴ = 1 := by
      rw [show Vᴴ = Uᴴ.submatrix p id from rfl, show V = U.submatrix id p from rfl,
        Matrix.submatrix_mul_equiv, hU, Matrix.submatrix_id_id]
    refine ⟨l.trans p.toEmbedding, ?_, ?_⟩
    · ext x
      obtain ⟨x,rfl⟩ := p.surjective x
      change (∃ i, p (l i) = p x) ↔ ¬∃ j, c j = p x
      simp only [← hp, p.injective.eq_iff]
      refine Fin.addCases (motive := fun x => (∃ i, l i = x) ↔ ¬∃ j, r j = x) ?_ ?_ x
      · intro i
        simp [l,r,Fin.ext_iff]
        omega
      · intro j
        simp [l,r,Fin.ext_iff]
        omega
    · have h₁ : V.submatrix (Fin.castAdd e) (Fin.castAdd e) =
          F.submatrix id (l.trans p.toEmbedding) := by
        ext i j
        exact congrFun (h i) (p (l j))
      have h₂ : V.submatrix (Fin.natAdd d) (Fin.natAdd d) = G.submatrix id c := by
        ext i j
        exact congrArg (U (r i)) (hp j)
      have hh := complementary_blocks V hv
      rw [h₁,h₂] at hh
      exact hh.symm

theorem dual {d n} (hd : d ≤ n) (H : AtRank (n-d) n) : AtRank d n := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_sub_cancel_left] at H
  intro F hF t ht
  obtain ⟨G,hG,h⟩ := complementary_frame F hF
  have hg : Floor G t := by
    intro c
    obtain ⟨s,_,hm⟩ := h c.toEmbedding
    exact (floor_injective ht s).trans_eq hm.symm
  have hh := H G hG t hg
  rwa [Nat.choose_symm_of_eq_add (show d+b=b+d by omega)] at hh

end CeilingProof
