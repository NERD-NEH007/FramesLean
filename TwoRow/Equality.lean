import TwoRow.Null

/-! Rigidity of the weights at equality in the two-kernel bound. -/
namespace TwoRow
noncomputable section
open Matrix CeilingProof FramesCeiling Finset

variable {n : ℕ} {p : Fin n → Point} {w : Fin n → ℝ}
variable {A : ℝ → ℝ} {a b l m : ℝ}

set_option maxHeartbeats 1700000 in
theorem Bound.equality (h : Bound A a b l) (g : Balanced p w)
    (hm : 0 < m) (hb : 0 < b)
    (hp : ∀ i j, i ≠ j → 2*m ≤ w i*w j*(1-dot (p i) (p j)))
    (he : 2*m*((n:ℝ)*(n*a) - n*A 1) = 4*b) :
    (∀ i, (n:ℝ) * w i = 2) ∧
    (∀ i, ∑ j, A (dot (p i) (p j)) = (n:ℝ)*a) ∧
    ∀ i j, i ≠ j → A (dot (p i) (p j)) = 0 ∨
      2*m = w i*w j*(1-dot (p i) (p j)) := by
  let U (u v : Point) := A (dot u v) - a
  let V (u v : Point) := b + l*dot u v - (1-dot u v)*A (dot u v)
  let t (i j : Fin n) := dot (p i) (p j)
  let R (i j : Fin n) := w i*w j*((1-t i j)*A (t i j)) -
    2*m*(A (t i j) - if i = j then A 1 else 0)
  have hr (i j : Fin n) : 0 ≤ R i j := by
    unfold R
    by_cases hij : i = j
    · subst j
      simp [t]
    · rw [if_neg hij, sub_zero, sub_nonneg, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hp i j hij) (h.nn _ (dot_ge _ _))
  let u (i : Fin n) := ∑ j, (1:ℝ)*1*U (p i) (p j)
  let v (i : Fin n) := ∑ j, w i*w j*V (p i) (p j)
  let r (i : Fin n) := ∑ j, R i j
  have site (i : Fin n) : r i + v i + 2*m*u i =
      2*w i*b - 2*m*((n:ℝ)*a - A 1) := by
    have e (j : Fin n) : R i j + w i*w j*V (p i) (p j) + 2*m*(1*1*U (p i) (p j)) =
        w i*b*w j + w i*l*(w j * dot (p i) (p j)) -
        2*m*(a - if i = j then A 1 else 0) := by unfold R V U t; ring
    unfold r v u
    rw [Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    simp only [e, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, g.total,
      g.at_site, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq, mem_univ, if_true]
    ring
  have hu : 0 ≤ ∑ i, u i := h.low n p (fun _ => 1)
  have hv : 0 ≤ ∑ i, v i := h.high n p w
  have hri (i : Fin n) : 0 ≤ r i := Finset.sum_nonneg fun j _ => hr i j
  have hr' : 0 ≤ ∑ i, r i := Finset.sum_nonneg fun i _ => hri i
  have sum : (∑ i, r i) + (∑ i, v i) + 2*m*(∑ i, u i) = 0 := by
    rw [Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    simp only [site, sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, g.total,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [he]
  have hm' : 0 ≤ 2*m*(∑ i, u i) := mul_nonneg (by positivity) hu
  have zu : ∑ i, u i = 0 := by
    apply (mul_eq_zero.mp (show 2*m*(∑ i, u i) = 0 by linarith only [sum,hm',hr',hv])).resolve_left
    positivity
  have zv : ∑ i, v i = 0 := by linarith only [sum,hm',hr',hv]
  have zr : ∑ i, r i = 0 := by linarith only [sum,hm',hr',hv]
  have zr' (i : Fin n) : r i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hri j)).mp zr i (mem_univ i)
  have zui (i : Fin n) : u i = 0 := by
    have e := h.low.null_row (by intro x y; rw [dot_comm]) p (fun _ => 1) zu i
    simpa only [u, U, one_mul] using e
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have zvi : v i = 0 := by
      have e := h.high.null_row (by intro x y; rw [dot_comm]) p w zv i
      unfold v V
      simp only [mul_assoc (w i) (w _), ← Finset.mul_sum, e, mul_zero]
    have k := site i
    rw [zr' i, zui, zvi] at k
    apply mul_left_cancel₀ (show 2*b ≠ 0 by positivity)
    linear_combination - (n:ℝ) * k + he
  · intro i
    simpa only [u, U, one_mul, Finset.sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, sub_eq_zero] using zui i
  · intro i j hij
    have z : R i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hr i k)).mp (zr' i) j (mem_univ j)
    unfold R at z
    rw [if_neg hij, sub_zero, ← mul_assoc, ← sub_mul, mul_eq_zero, sub_eq_zero] at z
    exact z.elim (fun e => Or.inr e.symm) Or.inl

end
end TwoRow
