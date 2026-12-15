import TwoRow.Additional
import TwoRow.Null

/-! A one-site perturbation of the weighted and unweighted kernel inequalities. -/
namespace Eight
noncomputable section
open Finset TwoRow

variable {n : ℕ} {p : Fin n → Point} {w : Fin n → ℝ} {m a b l : ℝ} {A : ℝ → ℝ}

def gap (p : Fin n → Point) (w : Fin n → ℝ) (m : ℝ) (i j : Fin n) :=
  if i = j then 0 else w i * w j * (1-dot (p i) (p j)) - 2*m

def penalty (p : Fin n → Point) (w : Fin n → ℝ) (m : ℝ) (A : ℝ → ℝ) (i j : Fin n) :=
  gap p w m i j * A (dot (p i) (p j))

theorem gap_total (g : Balanced p w) (i : Fin n) (m : ℝ) :
    ∑ j, gap p w m i j = 2*w i - 2*m*((n:ℝ)-1) := by
  have e (j : Fin n) : gap p w m i j =
      w i*w j - w i*(w j * dot (p i) (p j)) - 2*m + (if i = j then 2*m else 0) := by
    by_cases h : i = j
    · subst j; simp [gap]
    · rw [gap, if_neg h, if_neg h]; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum,
    g.total, g.at_site, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq, mem_univ, if_true]
  ring

theorem perturb (K : Fin n → Fin n → ℝ) (hs : ∀ i j, K i j = K j i) (k : Fin n) (z : ℝ) :
    let f (i : Fin n) := 1 + if k = i then z else 0
    ∑ i, ∑ j, f i*f j*K i j = (∑ i, ∑ j, K i j) + 2*z*(∑ j, K k j) + z^2*K k k := by
  intro f
  have e (i j : Fin n) : f i*f j*K i j =
      K i j + (if k = i then z*K k j else 0) +
      (if k = j then z*K k i else 0) +
      (if k = i then (if k = j then z^2*K k k else 0) else 0) := by
    by_cases hi : k = i <;> by_cases hj : k = j
    · subst i; subst j; simp [f]; ring
    · subst i; simp [f,hj]; ring
    · subst j; simp [f,hi,hs i k]; ring
    · simp [f,hi,hj]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, if_true,
    Finset.sum_ite_irrel, sum_const_zero, ← Finset.mul_sum]
  ring

theorem twice_row {R : Fin n → Fin n → ℝ}
    (hs : ∀ i j, R i j = R j i) (hn : ∀ i j, 0 ≤ R i j) (hz : ∀ i, R i i = 0) (k : Fin n) :
    2*(∑ j, R k j) ≤ ∑ i, ∑ j, R i j := by
  have e (i j : Fin n) : (if k = i then R k j else 0) +
      (if k = j then R k i else 0) ≤ R i j := by
    by_cases hi : k = i <;> by_cases hj : k = j
    · subst i; subst j; simp [hz]
    · subst i; simp [hj]
    · subst j; simp [hi,hs i k]
    · simpa only [if_neg hi, if_neg hj, add_zero] using hn i j
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => e i j
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, if_true,
    Finset.sum_ite_irrel, sum_const_zero, two_mul] using h

set_option maxHeartbeats 1000000 in
theorem budget (h : Bound A a b l) (g : Balanced p w) (hm : 0 ≤ m)
    (hp : ∀ i j, i ≠ j → 2*m ≤ w i*w j*(1-dot (p i) (p j)))
    (k : Fin n) (z : ℝ) :
    2*(1+z)*(∑ j, penalty p w m A k j) ≤
      4*b - 2*m*((n:ℝ)*(n*a) - n*A 1) + 2*z*(2*b*w k - 2*m*(n*a - A 1)) +
        z^2*((b+l)*(w k)^2 + 2*m*(A 1 - a)) := by
  let R := penalty p w m A
  let K (i j : Fin n) := b*w i*w j + l*w i*(w j*dot (p i) (p j)) -
    2*m*(a - if i = j then A 1 else 0)
  have sr (i j : Fin n) : R i j = R j i := by
    unfold R penalty gap
    rw [dot_comm, mul_comm (w i) (w j)]
    by_cases e : i = j
    · subst j; rfl
    · rw [if_neg e, if_neg (Ne.symm e)]
  have sk (i j : Fin n) : K i j = K j i := by
    unfold K
    rw [dot_comm]
    by_cases e : i = j
    · subst j; rfl
    · rw [if_neg e, if_neg (Ne.symm e)]
      ring
  have row (i : Fin n) : ∑ j, K i j = 2*b*w i - 2*m*(n*a - A 1) := by
    simp only [K, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, g.total,
      g.at_site, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq, mem_univ, if_true]
    ring
  have tot : ∑ i, ∑ j, K i j = 4*b - 2*m*((n:ℝ)*(n*a) - n*A 1) := by
    simp only [row, sum_sub_distrib, ← Finset.mul_sum, g.total, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have kd : K k k = (b+l)*(w k)^2 + 2*m*(A 1 - a) := by simp [K]; ring
  have rd (i : Fin n) : R i i = 0 := by simp [R,penalty,gap]
  have rn (i j : Fin n) : 0 ≤ R i j := by
    apply mul_nonneg _ (h.nn _ (dot_ge _ _))
    unfold gap
    split
    · exact le_rfl
    · exact sub_nonneg.mpr (hp i j (by assumption))
  let f (i : Fin n) : ℝ := 1 + if k = i then z else 0
  have ee (i j : Fin n) :
      f i*f j*K i j - f i*f j*R i j =
        (f i*w i)*(f j*w j)*(b+l*dot (p i) (p j) - (1-dot (p i) (p j))*A (dot (p i) (p j))) +
        2*m*(f i*f j*(A (dot (p i) (p j)) - a)) := by
    unfold R K penalty gap
    by_cases hij : i = j
    · subst j; simp only [dot_self, if_true]; ring
    · simp only [if_neg hij]; ring
  have hk : 0 ≤ ∑ i, ∑ j, (f i*f j*K i j - f i*f j*R i j) := by
    simp only [ee, sum_add_distrib, ← Finset.mul_sum]
    exact add_nonneg (h.high n p (fun i => f i*w i)) (mul_nonneg (by positivity) (h.low n p f))
  simp only [sum_sub_distrib] at hk
  unfold f at hk
  rw [perturb K sk k z, perturb R sr k z, rd, kd, tot, row] at hk
  change 2*(1+z)*(∑ j, R k j) ≤ _
  linarith only [hk, twice_row sr rn rd k]

end
end Eight
