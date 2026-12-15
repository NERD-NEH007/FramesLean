import TwoRow.Equality

/-! Recover the nearest-neighbor count and the unique antipode from the equality conditions. -/
namespace TwoRow
noncomputable section
open Matrix CeilingProof FramesCeiling Finset

variable {n : ℕ}

def countAt (p : Fin n → Point) (i : Fin n) (c : ℝ) :=
  (Finset.univ.filter (fun j => dot (p i) (p j) = c)).card

def Geometry (F : Mat 2 n) (a c : ℝ) (k : ℕ) : Prop :=
  (∀ i, energy F i = a) ∧
  ∃ p : Fin n → Point, (∀ i, Lifts (F 0 i) (F 1 i) a (p i)) ∧
    (∀ i j, i ≠ j → dot (p i) (p j) = c ∨ dot (p i) (p j) = -c ∨ dot (p i) (p j) = -1) ∧
    (∀ i, countAt p i c = k ∧ countAt p i (-1) = 1)

theorem sum_indicator (p : Fin n → Point) (i : Fin n) (d x : ℝ) :
    (∑ j, if dot (p i) (p j) = d then x else 0) = (countAt p i d : ℝ) * x := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

set_option maxHeartbeats 1000000 in
theorem census (p : Fin n → Point) {a c : ℝ} {k : ℕ}
    (ha : 0 < a) (hc : 0 ≤ c) (hc1 : c < 1) (hb : Balanced p (fun _ => a))
    (hd : ∀ i j, i ≠ j → dot (p i) (p j) = c ∨ dot (p i) (p j) = -c ∨ dot (p i) (p j) = -1)
    (hk : (n:ℝ)*c = 2*c*(k+1))
    (A : ℝ → ℝ) (hpos : 0 < A c) (hm : A (-1) = 0) (hz : c ≠ 0 → A (-c) = 0)
    (he : ∀ i, ∑ j, A (dot (p i) (p j)) = A 1 + k*A c) :
    ∀ i, countAt p i c = k ∧ countAt p i (-1) = 1 := by
  intro i
  have con (j : Fin n) : A (dot (p i) (p j)) =
      (if i = j then A 1 else 0) + if dot (p i) (p j) = c then A c else 0 := by
    by_cases hij : i = j
    · subst j
      simp [ne_of_gt hc1]
    rw [if_neg hij, zero_add]
    rcases hd i j hij with h|h|h
    · simp [h]
    · by_cases h0 : c = 0
      · simp [h, h0]
      · rw [h, if_neg (by intro e; apply h0; linarith : -c ≠ c), hz h0]
    · simp [h, hm, show (-1:ℝ) ≠ c by linarith]
  have ck : (countAt p i c : ℝ) = k := by
    have eq := he i
    simp only [con, sum_add_distrib, Finset.sum_ite_eq, mem_univ, if_true, sum_indicator] at eq
    exact mul_right_cancel₀ hpos.ne' (add_left_cancel eq)
  have rep (j : Fin n) : dot (p i) (p j) =
      -c + (if i = j then 1+c else 0) +
        (if dot (p i) (p j) = c then 2*c else 0) -
        (if dot (p i) (p j) = -1 then 1-c else 0) := by
    by_cases hij : i = j
    · subst j
      rw [dot_self, if_pos rfl, if_neg (ne_of_gt hc1), if_neg (by norm_num : (1:ℝ) ≠ -1)]
      ring
    rw [if_neg hij]
    rcases hd i j hij with h|h|h <;> rw [h] <;> split_ifs <;> first | contradiction | linarith
  have z : ∑ j, dot (p i) (p j) = 0 := by
    have h := hb.at_site i
    rw [← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left ha.ne'
  have opp : (countAt p i (-1) : ℝ) = 1 := by
    rw [Finset.sum_congr rfl (fun j _ => rep j)] at z
    simp only [sum_sub_distrib, sum_add_distrib, Finset.sum_ite_eq, mem_univ, if_true,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_indicator, ck] at z
    apply mul_right_cancel₀ (show 1-c ≠ 0 by linarith)
    linarith only [z,hk]
  exact ⟨by exact_mod_cast ck, by exact_mod_cast opp⟩

end
end TwoRow
