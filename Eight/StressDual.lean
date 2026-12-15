import Eight.RimTable

/-! Dual certificates for stationarity in reading coordinates. -/
namespace Eight.StressDual
noncomputable section
open Rebuild Finset

abbrev Test := Site → Site → ℤ

def K (P : Model) (p : Test) (i j : Site) : ℝ :=
  ∑ k, (p i k : ℝ) * (100 * P.d j k)

theorem dual (P : Model) (p : Test)
    (delta : ∀ i, P.X.delta (P.order i) ≤ 0)
    (col : ∀ k, 0 < ∑ i, (p i k : ℝ))
    (diag : ∀ i, 0 ≤ K P p i i)
    (pair : ∀ i j, P.X.a (P.order i) (P.order j) ≠ 0 → K P p i j + K P p j i ≤ 0) : False := by
  let w := fun i j => P.X.a (P.order i) (P.order j)
  let f := fun i j => w i j * K P p i j
  have step (i k) : P.X.delta (P.order i) * P.d i k +
      ∑ j, w i j * P.d j k = P.X.r (P.order k) := by
    have e := P.X.column_field (P.order k) (P.order i)
    rw [← Equiv.sum_comp P.order (fun j => P.X.a (P.order i) j * P.X.d j (P.order k))] at e
    exact e
  have line (i) : ∑ k, (p i k : ℝ) * (100 * P.X.r (P.order k)) =
      P.X.delta (P.order i) * K P p i i + ∑ j, f i j := by
    simp only [f,K,← step i,mul_add,mul_sum]
    rw [sum_add_distrib,sum_comm (f := fun k j => (p i k:ℝ) * (100 * (w i j * P.d j k)))]
    congr 1
    · exact sum_congr rfl fun k _ => by ring
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have neg : (∑ i, ∑ j, f i j) ≤ 0 := by
    have u : (∑ i, ∑ j, (f i j + f j i)) ≤ 0 := by
      refine sum_nonpos fun i _ => sum_nonpos fun j _ => ?_
      have h : w j i = w i j := P.X.symm _ _
      unfold f
      rw [h,← mul_add]
      by_cases t : w i j = 0
      · rw [t,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (P.X.nn _ _) (pair i j t)
    simp only [sum_add_distrib] at u
    have rev : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
    linarith only [u,rev]
  have v : 0 < ∑ i, ∑ k, (p i k : ℝ) * (100 * P.X.r (P.order k)) := by
    rw [sum_comm]
    simp only [← sum_mul]
    exact sum_pos (fun k _ => mul_pos (col k) (mul_pos (by norm_num) (P.X.pos_r _))) univ_nonempty
  simp only [line,sum_add_distrib] at v
  exact v.not_ge (add_nonpos (sum_nonpos fun i _ =>
    mul_nonpos_of_nonpos_of_nonneg (delta i) (diag i)) neg)

theorem negative (X : Stationary) (r : ∀ i, 10 ≤ X.r i) (i : Site) : X.delta i ≤ 0 := by
  have h : 10 * X.r i ≤ ∑ j, X.a i j * X.r j := by
    calc
      10 * X.r i = ∑ j, X.a i j * 10 := by rw [← sum_mul,X.load,mul_comm]
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (r j) (X.nn i j)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith only [h,r i,X.upper]) (X.pos_r i).le

end
end Eight.StressDual
