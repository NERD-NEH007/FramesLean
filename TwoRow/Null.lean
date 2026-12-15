import TwoRow.Bounds

/-! A vector of zero quadratic energy lies in the kernel of a positive symmetric matrix. -/
namespace TwoRow
noncomputable section
open Finset

theorem dot_comm (u v : Point) : dot u v = dot v u := by unfold dot; ring

theorem Pos.null_row {K : Point → Point → ℝ} (hk : Pos K)
    (symm : ∀ u v, K u v = K v u)
    {n : ℕ} (p : Fin n → Point) (w : Fin n → ℝ)
    (hz : ∑ i, ∑ j, w i * w j * K (p i) (p j) = 0) (k : Fin n) :
    ∑ j, w j * K (p k) (p j) = 0 := by
  let r := ∑ j, w j * K (p k) (p j)
  let d := K (p k) (p k)
  have hd : 0 ≤ d := by
    simpa [d] using hk 1 (fun _ => p k) (fun _ => 1)
  have test (x : ℝ) : 0 ≤ 2*x*r + x^2*d := by
    let f (i : Fin n) := w i + if k = i then x else 0
    have e (i j : Fin n) : f i * f j * K (p i) (p j) =
        w i * w j * K (p i) (p j) +
        (if k = i then x * (w j * K (p k) (p j)) else 0) +
        (if k = j then x * (w i * K (p k) (p i)) else 0) +
        (if k = i then (if k = j then x^2*d else 0) else 0) := by
      by_cases hi : k = i <;> by_cases hj : k = j
      · subst i; subst j; simp [f,d]; ring
      · subst i; simp [f,hj]; ring
      · subst j; simp [f,hi,symm (p i) (p k)]; ring
      · simp [f,hi,hj]
    have h := hk n p f
    simp only [e, Finset.sum_add_distrib, hz, Finset.sum_ite_eq, mem_univ, if_true,
      Finset.sum_ite_irrel, sum_const_zero, ← Finset.mul_sum] at h
    unfold r
    linarith only [h]
  have hd' : 0 < d+1 := by linarith
  have h : 0 ≤ -(r^2) * (d+2) := by
    calc
      _ ≤ (d+1)^2 * (2*(-r/(d+1))*r + (-r/(d+1))^2*d) :=
        mul_nonneg (sq_nonneg _) (test _)
      _ = _ := by field_simp; ring
  change r = 0
  by_contra hne
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hne))
    (show 0 < d+2 by linarith)).not_ge h

theorem Balanced.at_site {n : ℕ} {p : Fin n → Point} {w : Fin n → ℝ}
    (h : Balanced p w) (i : Fin n) : ∑ j, w j * dot (p i) (p j) = 0 := by
  have e (j : Fin n) : w j * dot (p i) (p j) =
      (p i).x * (w j * (p j).x) + (p i).y * (w j * (p j).y) +
      (p i).z * (w j * (p j).z) := by unfold dot; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h.x, h.y, h.z, mul_zero, add_zero]

end
end TwoRow
