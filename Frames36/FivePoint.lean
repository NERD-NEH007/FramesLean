/-
Frames36.FivePoint: the five-point lemma of the paper, the normalization.
A real symmetric 5 x 5 matrix D with zero diagonal, off-diagonal entries >= m > 0 and det D = 0 has
sum_{i,j} D_ij >= 24 m (that is, sum_{i<j} D_ij >= 12 m).
Step (i): a kernel vector has at least two positive and at least two negative entries. Flip the sign so that
exactly two are positive, move them to positions 0, 1 by a permutation, and apply `five_point_core`.
-/
import Frames36.FivePointCore
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.BigOperators.Fin

namespace Frames36

open Matrix

/-- `five_point_core` after a permutation `σ` that puts the two positive entries of the kernel vector first. -/
theorem five_point_perm (D : Matrix (Fin 5) (Fin 5) ℝ) (m : ℝ) (hm : 0 < m)
    (hsym : ∀ i j, D i j = D j i) (hdiag : ∀ i, D i i = 0) (hoff : ∀ i j, i ≠ j → m ≤ D i j)
    (v : Fin 5 → ℝ) (hv : D *ᵥ v = 0) (σ : Equiv.Perm (Fin 5))
    (h0 : 0 < v (σ 0)) (h1 : 0 < v (σ 1)) (h2 : v (σ 2) ≤ 0) (h3 : v (σ 3) ≤ 0) (h4 : v (σ 4) ≤ 0) :
    24 * m ≤ ∑ i, ∑ j, D i j := by
  have hsum : ∑ i, ∑ j, D i j = ∑ i, ∑ j, D (σ i) (σ j) := by
    calc ∑ i, ∑ j, D i j = ∑ i, ∑ j, D (σ i) j := (Equiv.sum_comp σ (fun i => ∑ j, D i j)).symm
      _ = ∑ i, ∑ j, D (σ i) (σ j) := by
        congr 1; ext i; exact (Equiv.sum_comp σ (fun j => D (σ i) j)).symm
  have row : ∀ i, ∑ j, D (σ i) (σ j) * v (σ j) = 0 := by
    intro i
    have h := congrFun hv (σ i)
    rw [Matrix.mulVec_apply_eq_sum] at h
    rw [Equiv.sum_comp σ (fun j => D (σ i) j * v j)]
    exact h
  have off : ∀ i j : Fin 5, i ≠ j → m ≤ D (σ i) (σ j) := fun i j h => hoff _ _ (σ.injective.ne h)
  have R0 := row 0
  have R1 := row 1
  have R2 := row 2
  have R3 := row 3
  have R4 := row 4
  have s10 := hsym (σ 1) (σ 0)
  have s20 := hsym (σ 2) (σ 0)
  have s21 := hsym (σ 2) (σ 1)
  have s30 := hsym (σ 3) (σ 0)
  have s31 := hsym (σ 3) (σ 1)
  have s32 := hsym (σ 3) (σ 2)
  have s40 := hsym (σ 4) (σ 0)
  have s41 := hsym (σ 4) (σ 1)
  have s42 := hsym (σ 4) (σ 2)
  have s43 := hsym (σ 4) (σ 3)
  rw [hsum]
  simp only [Fin.sum_univ_five, hdiag, zero_mul, zero_add, add_zero, s10, s20, s21, s30, s31, s32, s40, s41, s42,
    s43] at R0 R1 R2 R3 R4 ⊢
  have core := five_point_core m (D (σ 0) (σ 1)) (D (σ 0) (σ 2)) (D (σ 0) (σ 3)) (D (σ 0) (σ 4))
    (D (σ 1) (σ 2)) (D (σ 1) (σ 3)) (D (σ 1) (σ 4)) (D (σ 2) (σ 3)) (D (σ 2) (σ 4)) (D (σ 3) (σ 4))
    (v (σ 0)) (v (σ 1)) (-v (σ 2)) (-v (σ 3)) (-v (σ 4)) hm
    (off 0 1 (by decide)) (off 0 2 (by decide)) (off 0 3 (by decide)) (off 0 4 (by decide))
    (off 1 2 (by decide)) (off 1 3 (by decide)) (off 1 4 (by decide)) (off 2 3 (by decide))
    (off 2 4 (by decide)) (off 3 4 (by decide)) h0 h1 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

/-- Step (i): a kernel vector with at most one positive entry (all entries off `p` are `≤ 0`) is zero. -/
theorem kernel_one_pos (D : Matrix (Fin 5) (Fin 5) ℝ) (m : ℝ) (hm : 0 < m)
    (hdiag : ∀ i, D i i = 0) (hoff : ∀ i j, i ≠ j → m ≤ D i j)
    (w : Fin 5 → ℝ) (hw : D *ᵥ w = 0) (p : Fin 5) (hp : ∀ j, j ≠ p → w j ≤ 0) : w = 0 := by
  have rowp : ∑ j, D p j * w j = 0 := by
    have h := congrFun hw p
    rwa [Matrix.mulVec_apply_eq_sum] at h
  have hnp : ∀ j ∈ (Finset.univ : Finset (Fin 5)), D p j * w j ≤ 0 := by
    intro j _
    by_cases hj : j = p
    · subst hj; simp [hdiag]
    · exact mul_nonpos_of_nonneg_of_nonpos (le_trans hm.le (hoff p j (Ne.symm hj))) (hp j hj)
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hnp).1 rowp
  have hwj : ∀ j, j ≠ p → w j = 0 := by
    intro j hj
    rcases mul_eq_zero.1 (hz j (Finset.mem_univ _)) with h | h
    · exact absurd h (ne_of_gt (lt_of_lt_of_le hm (hoff p j (Ne.symm hj))))
    · exact h
  obtain ⟨i, hi⟩ := exists_ne p
  have rowi : ∑ j, D i j * w j = 0 := by
    have h := congrFun hw i
    rwa [Matrix.mulVec_apply_eq_sum] at h
  rw [Finset.sum_eq_single p (fun j _ hj => by rw [hwj j hj, mul_zero])
    (fun h => absurd (Finset.mem_univ p) h)] at rowi
  have hwp : w p = 0 := (mul_eq_zero.1 rowi).resolve_left (ne_of_gt (lt_of_lt_of_le hm (hoff i p hi)))
  funext j
  by_cases hj : j = p
  · subst hj; exact hwp
  · exact hwj j hj

/-- Step (i): a nonzero kernel vector has two distinct positive entries. -/
theorem kernel_two_pos (D : Matrix (Fin 5) (Fin 5) ℝ) (m : ℝ) (hm : 0 < m)
    (hdiag : ∀ i, D i i = 0) (hoff : ∀ i j, i ≠ j → m ≤ D i j)
    (w : Fin 5 → ℝ) (hw : D *ᵥ w = 0) (hw0 : w ≠ 0) : ∃ p q, p ≠ q ∧ 0 < w p ∧ 0 < w q := by
  by_contra hcon
  by_cases h : ∃ p, 0 < w p
  · obtain ⟨p, hp⟩ := h
    refine hw0 (kernel_one_pos D m hm hdiag hoff w hw p (fun j hj => ?_))
    by_contra hc
    exact hcon ⟨p, j, Ne.symm hj, hp, lt_of_not_ge hc⟩
  · refine hw0 (kernel_one_pos D m hm hdiag hoff w hw 0 (fun j _ => ?_))
    by_contra hc
    exact h ⟨j, lt_of_not_ge hc⟩

/-- **Five-point lemma.** -/
theorem five_point (D : Matrix (Fin 5) (Fin 5) ℝ) (m : ℝ) (hm : 0 < m)
    (hsym : ∀ i j, D i j = D j i) (hdiag : ∀ i, D i i = 0) (hoff : ∀ i j, i ≠ j → m ≤ D i j)
    (hdet : D.det = 0) : 24 * m ≤ ∑ i, ∑ j, D i j := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hnv : D *ᵥ (-v) = 0 := by rw [Matrix.mulVec_neg, hv, neg_zero]
  have key : ∀ w : Fin 5 → ℝ, D *ᵥ w = 0 → ∀ p q, p ≠ q → 0 < w p → 0 < w q →
      (∀ j, j ≠ p → j ≠ q → w j ≤ 0) → 24 * m ≤ ∑ i, ∑ j, D i j := by
    intro w hw p q hpq hp hq hrest
    let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 p * Equiv.swap 1 (Equiv.swap 0 p q)
    have hq0 : Equiv.swap 0 p q ≠ 0 := by
      intro h
      have h' : Equiv.swap 0 p q = Equiv.swap 0 p p := by rw [h, Equiv.swap_apply_right]
      exact hpq ((Equiv.swap 0 p).injective h').symm
    have e0 : σ 0 = p := by
      simp only [σ, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hq0), Equiv.swap_apply_left]
    have e1 : σ 1 = q := by
      simp only [σ, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_self]
    have hk : ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → w (σ k) ≤ 0 := fun k h0 h1 =>
      hrest _ (by rw [← e0]; exact σ.injective.ne h0) (by rw [← e1]; exact σ.injective.ne h1)
    exact five_point_perm D m hm hsym hdiag hoff w hw σ (by rw [e0]; exact hp) (by rw [e1]; exact hq)
      (hk 2 (by decide) (by decide)) (hk 3 (by decide) (by decide)) (hk 4 (by decide) (by decide))
  obtain ⟨p, q, hpq, hp, hq⟩ := kernel_two_pos D m hm hdiag hoff v hv hv0
  obtain ⟨r, s, hrs, hr, hs⟩ := kernel_two_pos D m hm hdiag hoff (-v) hnv (neg_ne_zero.2 hv0)
  by_cases hA : ∀ j, j ≠ p → j ≠ q → v j ≤ 0
  · exact key v hv p q hpq hp hq hA
  by_cases hB : ∀ j, j ≠ r → j ≠ s → (-v) j ≤ 0
  · exact key (-v) hnv r s hrs hr hs hB
  exfalso
  simp only [not_forall, not_le] at hA hB
  obtain ⟨u, hup, huq, hu⟩ := hA
  obtain ⟨t, htr, hts, ht⟩ := hB
  have cP : 2 < (Finset.univ.filter (fun j => 0 < v j)).card :=
    Finset.two_lt_card.2 ⟨p, by simp [hp], q, by simp [hq], u, by simp [hu], hpq, Ne.symm hup, Ne.symm huq⟩
  have cN : 2 < (Finset.univ.filter (fun j => 0 < (-v) j)).card :=
    Finset.two_lt_card.2 ⟨r, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hr,
      s, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hs,
      t, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ht, hrs, Ne.symm htr, Ne.symm hts⟩
  have sub : Finset.univ.filter (fun j => 0 < (-v) j) ⊆ Finset.univ.filter (fun j => ¬ 0 < v j) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply] at hj ⊢
    linarith
  have tot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5))) (fun j => 0 < v j)
  have le := Finset.card_le_card sub
  rw [Finset.card_univ, Fintype.card_fin] at tot
  omega

end Frames36
