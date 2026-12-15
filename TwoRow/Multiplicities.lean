import TwoRow.Rigidity

/-! Counts of the actual squared two-column determinants in every optimal frame. -/
namespace TwoRow
noncomputable section
open Matrix CeilingProof FramesCeiling Finset

variable {n : ℕ}

/-- Number of columns giving the specified squared determinant against column i.
The self-pair has value zero. All the queried values below are strictly positive. -/
def multiplicity (F : Mat 2 n) (i : Fin n) (m : ℝ) :=
  (Finset.univ.filter (fun j => ‖F 0 i * F 1 j - F 1 i * F 0 j‖^2 = m)).card

theorem lift_count {F : Mat 2 n} {p : Fin n → Point} {s : ℝ} (hs : 0 < s)
    (h : ∀ i, Lifts (F 0 i) (F 1 i) s (p i)) (i : Fin n) {c m : ℝ}
    (he : 2*m = s*s*(1-c)) : multiplicity F i m = countAt p i c := by
  unfold multiplicity countAt
  congr 1
  apply Finset.filter_congr
  intro j _
  rw [Complex.sq_norm]
  change detSq (F 0 i) (F 1 i) (F 0 j) (F 1 j) = m ↔ _
  have e := (h i).det (h j)
  constructor
  · intro hd
    rw [hd, he] at e
    linarith only [mul_left_cancel₀ (by positivity : s*s ≠ 0) e]
  · intro hd
    rw [hd, ← he] at e
    linarith only [e]

theorem counts_total {p : Fin n → Point} {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : ∀ i j, i ≠ j → dot (p i) (p j) = c ∨ dot (p i) (p j) = -c ∨ dot (p i) (p j) = -1)
    (i : Fin n) :
    countAt p i c + countAt p i (-c) + countAt p i (-1) + 1 = n := by
  have e (j : Fin n) :
      (if dot (p i) (p j) = c then 1 else 0) +
      (if dot (p i) (p j) = -c then 1 else 0) +
      (if dot (p i) (p j) = -1 then 1 else 0) +
      (if i = j then 1 else 0) = (1:ℝ) := by
    by_cases h : i = j
    · subst j
      simp [ne_of_gt hc1, show (1:ℝ) ≠ -c by linarith, show (1:ℝ) ≠ -1 by norm_num]
    rw [if_neg h]
    rcases hd i j h with d | d | d <;> rw [d] <;> split_ifs <;> first | contradiction | linarith
  have t := Finset.sum_congr (show (Finset.univ : Finset (Fin n)) = Finset.univ from rfl) (fun j _ => e j)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, if_true, sum_indicator,
    sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] at t
  exact_mod_cast t

theorem six_counts (F : Mat 2 6) (hp : F * Fᴴ = 1) (h : 1/18 ≤ minDet F (by decide)) :
    ∀ i, multiplicity F i (1/18) = 4 ∧ multiplicity F i (1/9) = 1 := by
  obtain ⟨_,p,hl,_,hc⟩ := six_rigidity F hp h
  intro i
  rw [lift_count (by norm_num) hl i (c := 0) (by norm_num),
      lift_count (by norm_num) hl i (c := -1) (by norm_num)]
  exact hc i

theorem twelve_counts (F : Mat 2 12) (hp : F * Fᴴ = 1)
    (h : (5 - Real.sqrt 5)/360 ≤ minDet F (by decide)) :
    ∀ i, multiplicity F i ((5 - Real.sqrt 5)/360) = 5 ∧
      multiplicity F i ((5 + Real.sqrt 5)/360) = 5 ∧ multiplicity F i (1/36) = 1 := by
  obtain ⟨_,p,hl,hd,hc⟩ := twelve_rigidity F hp h
  intro i
  have ht := counts_total (by positivity) (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]) hd i
  rw [(hc i).1, (hc i).2] at ht
  rw [lift_count (by norm_num) hl i (c := Real.sqrt 5 / 5) (by ring),
      lift_count (by norm_num) hl i (c := -(Real.sqrt 5 / 5)) (by ring),
      lift_count (by norm_num) hl i (c := -1) (by norm_num)]
  exact ⟨(hc i).1, by omega, (hc i).2⟩

end
end TwoRow
