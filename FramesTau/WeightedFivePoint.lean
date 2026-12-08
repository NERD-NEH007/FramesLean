/-
FramesTau.WeightedFivePoint: the weighted five-point lemma of the paper in matrix form, with the normalization of its proof.
A real symmetric 5 x 5 D with zero diagonal, det D = 0, m > 0, d >= 0 and D_ij >= m + d_i + d_j (i != j) has
sum_{i,j} D_ij >= 24 m + 8 sum d (ordered pairs; = 2 (12 m + 4 sum d) over i < j).
Normalization: a kernel vector has >= 2 positive and >= 2 negative entries (Frames36 `kernel_two_pos`); sort it
(`Tuple.sort`), flip the sign if three entries are positive, move the two positive entries first in decreasing order and
the others in increasing order, scale so that the two positive entries sum to 1, and apply `weighted_five_point_core`.
-/
import FramesTau.WeightedFivePointCore
import Frames36.FivePoint
import Mathlib.Data.Fin.Tuple.Sort

namespace FramesTau

open Matrix Frames36

/-- `weighted_five_point_core` after a permutation `σ` that puts the kernel vector in the core's order. -/
theorem weighted_five_point_perm (D : Matrix (Fin 5) (Fin 5) ℝ) (m : ℝ) (d : Fin 5 → ℝ) (hm : 0 < m) (hd : ∀ i, 0 ≤ d i)
    (hsym : ∀ i j, D i j = D j i) (hdiag : ∀ i, D i i = 0) (hoff : ∀ i j, i ≠ j → m + d i + d j ≤ D i j)
    (v : Fin 5 → ℝ) (hv : D *ᵥ v = 0) (σ : Equiv.Perm (Fin 5))
    (h01 : v (σ 1) ≤ v (σ 0)) (h1 : 0 < v (σ 1)) (h23 : v (σ 2) ≤ v (σ 3)) (h3 : v (σ 3) < 0)
    (h34 : v (σ 3) ≤ v (σ 4)) (h4 : v (σ 4) ≤ 0) :
    24 * m + 8 * ∑ i, d i ≤ ∑ i, ∑ j, D i j := by
  have hsum : ∑ i, ∑ j, D i j = ∑ i, ∑ j, D (σ i) (σ j) := by
    calc ∑ i, ∑ j, D i j = ∑ i, ∑ j, D (σ i) j := (Equiv.sum_comp σ (fun i => ∑ j, D i j)).symm
      _ = ∑ i, ∑ j, D (σ i) (σ j) := by
        congr 1; ext i; exact (Equiv.sum_comp σ (fun j => D (σ i) j)).symm
  have hdsum : ∑ i, d i = ∑ i, d (σ i) := (Equiv.sum_comp σ d).symm
  have row : ∀ i, ∑ j, D (σ i) (σ j) * v (σ j) = 0 := by
    intro i
    have h := congrFun hv (σ i)
    rw [Matrix.mulVec_apply_eq_sum] at h
    rw [Equiv.sum_comp σ (fun j => D (σ i) j * v j)]
    exact h
  have off : ∀ i j : Fin 5, i ≠ j → m + d (σ i) + d (σ j) ≤ D (σ i) (σ j) :=
    fun i j h => hoff _ _ (σ.injective.ne h)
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
  rw [hsum, hdsum]
  simp only [Fin.sum_univ_five, hdiag, zero_mul, zero_add, add_zero, s10, s20, s21, s30, s31, s32, s40, s41, s42,
    s43] at R0 R1 R2 R3 R4 ⊢
  have hP : 0 < v (σ 0) + v (σ 1) := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (v (σ 0) + v (σ 1))⁻¹ := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; exact inv_pos.2 hP
  have ha : v (σ 0) * k + v (σ 1) * k = 1 := by rw [← add_mul, hk, mul_inv_cancel₀ hP.ne']
  have e01 := mul_le_mul_of_nonneg_right h01 hk0.le
  have e23 := mul_le_mul_of_nonneg_right h23 hk0.le
  have e34 := mul_le_mul_of_nonneg_right h34 hk0.le
  have core := weighted_five_point_core m (d (σ 0)) (d (σ 1)) (d (σ 2)) (d (σ 3)) (d (σ 4))
    (D (σ 0) (σ 1)) (D (σ 0) (σ 2)) (D (σ 0) (σ 3)) (D (σ 0) (σ 4)) (D (σ 1) (σ 2)) (D (σ 1) (σ 3))
    (D (σ 1) (σ 4)) (D (σ 2) (σ 3)) (D (σ 2) (σ 4)) (D (σ 3) (σ 4))
    (v (σ 0) * k) (v (σ 1) * k) (-v (σ 2) * k) (-v (σ 3) * k) (-v (σ 4) * k)
    hm (hd _) (hd _) (hd _) (hd _) (hd _)
    (off 0 1 (by decide)) (off 0 2 (by decide)) (off 0 3 (by decide)) (off 0 4 (by decide))
    (off 1 2 (by decide)) (off 1 3 (by decide)) (off 1 4 (by decide)) (off 2 3 (by decide))
    (off 2 4 (by decide)) (off 3 4 (by decide))
    ha (by linarith) (mul_pos h1 hk0) (by linarith) (by linarith)
    (mul_nonneg (neg_nonneg.2 h4) hk0.le) (mul_pos (neg_pos.2 h3) hk0)
    (by linear_combination k * R0) (by linear_combination k * R1) (by linear_combination k * R2)
    (by linear_combination k * R3) (by linear_combination k * R4)
  linarith

/-- In a monotone `s : Fin 5 → ℝ`, two distinct positive entries force `s 3 > 0`. -/
theorem pos_top (s : Fin 5 → ℝ) (hs : Monotone s) (i j : Fin 5) (hij : i ≠ j) (hi : 0 < s i) (hj : 0 < s j) :
    0 < s 3 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact lt_of_lt_of_le hi (hs (by decide))
    | exact lt_of_lt_of_le hj (hs (by decide))

/-- In a monotone `s : Fin 5 → ℝ`, two distinct negative entries force `s 1 < 0`. -/
theorem neg_bot (s : Fin 5 → ℝ) (hs : Monotone s) (i j : Fin 5) (hij : i ≠ j) (hi : s i < 0) (hj : s j < 0) :
    s 1 < 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact lt_of_le_of_lt (hs (by decide)) hi
    | exact lt_of_le_of_lt (hs (by decide)) hj

/-- In a monotone `s : Fin 5 → ℝ`, three distinct negative entries force `s 2 < 0`. -/
theorem neg_three (s : Fin 5 → ℝ) (hs : Monotone s) (i j l : Fin 5) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hi : s i < 0) (hj : s j < 0) (hl : s l < 0) : s 2 < 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
    | exact absurd rfl hij
    | exact absurd rfl hil
    | exact absurd rfl hjl
    | exact lt_of_le_of_lt (hs (by decide)) hi
    | exact lt_of_le_of_lt (hs (by decide)) hj
    | exact lt_of_le_of_lt (hs (by decide)) hl

/-- The permutation `0 ↦ 4, 1 ↦ 3, 2 ↦ 0, 3 ↦ 1, 4 ↦ 2` (sorted order -> core order). -/
def tauP : Equiv.Perm (Fin 5) where
  toFun := ![4, 3, 0, 1, 2]
  invFun := ![2, 3, 4, 1, 0]
  left_inv := by decide
  right_inv := by decide

/-- A kernel vector whose sorted values have `s 3 > 0`, `s 1 < 0`, `s 2 ≤ 0` gives the weighted five-point inequality. -/
theorem weighted_five_point_sorted (D : Matrix (Fin 5) (Fin 5) ℝ) (m : ℝ) (d : Fin 5 → ℝ) (hm : 0 < m) (hd : ∀ i, 0 ≤ d i)
    (hsym : ∀ i j, D i j = D j i) (hdiag : ∀ i, D i i = 0) (hoff : ∀ i j, i ≠ j → m + d i + d j ≤ D i j)
    (w : Fin 5 → ℝ) (hw : D *ᵥ w = 0) (h3 : 0 < w (Tuple.sort w 3)) (h1 : w (Tuple.sort w 1) < 0)
    (h2 : w (Tuple.sort w 2) ≤ 0) :
    24 * m + 8 * ∑ i, d i ≤ ∑ i, ∑ j, D i j := by
  have hmono := Tuple.monotone_sort w
  have m01 : w (Tuple.sort w 0) ≤ w (Tuple.sort w 1) := hmono (by decide : (0 : Fin 5) ≤ 1)
  have m12 : w (Tuple.sort w 1) ≤ w (Tuple.sort w 2) := hmono (by decide : (1 : Fin 5) ≤ 2)
  have m34 : w (Tuple.sort w 3) ≤ w (Tuple.sort w 4) := hmono (by decide : (3 : Fin 5) ≤ 4)
  exact weighted_five_point_perm D m d hm hd hsym hdiag hoff w hw (Tuple.sort w * tauP) m34 h3 m01 h1 m12 h2

/-- **Weighted five-point lemma**, matrix form, ordered double sum. -/
theorem weighted_five_point (D : Matrix (Fin 5) (Fin 5) ℝ) (m : ℝ) (d : Fin 5 → ℝ) (hm : 0 < m) (hd : ∀ i, 0 ≤ d i)
    (hsym : ∀ i j, D i j = D j i) (hdiag : ∀ i, D i i = 0) (hoff : ∀ i j, i ≠ j → m + d i + d j ≤ D i j)
    (hdet : D.det = 0) :
    24 * m + 8 * ∑ i, d i ≤ ∑ i, ∑ j, D i j := by
  have hoff' : ∀ i j, i ≠ j → m ≤ D i j := fun i j h => by linarith [hoff i j h, hd i, hd j]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hnv : D *ᵥ (-v) = 0 := by rw [Matrix.mulVec_neg, hv, neg_zero]
  obtain ⟨p, q, hpq, hp, hq⟩ := kernel_two_pos D m hm hdiag hoff' v hv hv0
  obtain ⟨r, s, hrs, hr, hs⟩ := kernel_two_pos D m hm hdiag hoff' (-v) hnv (neg_ne_zero.2 hv0)
  simp only [Pi.neg_apply, neg_pos] at hr hs
  set σ := Tuple.sort v with hσ
  have hmono : Monotone (v ∘ σ) := Tuple.monotone_sort v
  have h3 : 0 < v (σ 3) := pos_top (v ∘ σ) hmono (σ.symm p) (σ.symm q) (σ.symm.injective.ne hpq)
    (by simpa using hp) (by simpa using hq)
  have h1 : v (σ 1) < 0 := neg_bot (v ∘ σ) hmono (σ.symm r) (σ.symm s) (σ.symm.injective.ne hrs)
    (by simpa using hr) (by simpa using hs)
  by_cases h2 : v (σ 2) ≤ 0
  · exact weighted_five_point_sorted D m d hm hd hsym hdiag hoff v hv h3 h1 h2
  push_neg at h2
  set τ := Tuple.sort (-v) with hτ
  have hmono' : Monotone ((-v) ∘ τ) := Tuple.monotone_sort (-v)
  have h4 : 0 < v (σ 4) := lt_of_lt_of_le h3 (hmono (by decide : (3 : Fin 5) ≤ 4))
  have h3' : 0 < (-v) (τ 3) := pos_top ((-v) ∘ τ) hmono' (τ.symm r) (τ.symm s) (τ.symm.injective.ne hrs)
    (by simpa using hr) (by simpa using hs)
  have h1' : (-v) (τ 1) < 0 := neg_bot ((-v) ∘ τ) hmono' (τ.symm p) (τ.symm q) (τ.symm.injective.ne hpq)
    (by simpa using hp) (by simpa using hq)
  have inj : Function.Injective (fun i => τ.symm (σ i)) := τ.symm.injective.comp σ.injective
  have h2' : (-v) (τ 2) ≤ 0 := le_of_lt (neg_three ((-v) ∘ τ) hmono' (τ.symm (σ 2)) (τ.symm (σ 3))
    (τ.symm (σ 4)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (by simpa using h2) (by simpa using h3) (by simpa using h4))
  exact weighted_five_point_sorted D m d hm hd hsym hdiag hoff (-v) hnv h3' h1' h2'

end FramesTau
