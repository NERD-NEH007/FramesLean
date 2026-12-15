import Eight.AngularSum

/-! At a pole six contacts exceed the entire available second moment. -/
namespace Eight
noncomputable section
open Finset Matrix FramesCeiling CeilingProof

namespace Stationary

private theorem radius {r t S : ℝ} (lo : 7 ≤ r) (hi : r < 15) (tl : 7 ≤ t)
    (tu : t ≤ S - 938/33) (gap : 15 < r + t) (cost : S < 130/3) :
    (11/25*r)^2 ≤ r*t - S ∧ r*t - S ≤ (28/25*r)^2 := by
  have rp : 0 ≤ r := by linarith
  constructor
  · rcases le_total r 8 with h|h
    · linarith only [lo,h,cost,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr h),
        mul_le_mul_of_nonneg_left gap.le rp]
    linarith only [h,hi,cost,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hi.le),
      mul_le_mul_of_nonneg_left tl rp]
  linarith only [lo,sq_nonneg (r-7),mul_le_mul_of_nonneg_left tu rp,
    mul_nonneg (show 0 ≤ r-1 by linarith) (sub_nonneg.mpr cost.le)]

variable {X : Stationary} {o : Site} {z : Site → ℂ}

theorem Chart.mass (h : X.Chart o z) :
    (∑ j, X.d o j * ‖z j‖^2) = X.r o * (X.S - X.r o) := by
  have row (j : Site) :
      X.d o j * ‖z j‖^2 = X.r o * X.r j - X.S * X.d o j -
        if j = o then X.r o^2 else 0 := by
    by_cases g : j = o
    · subst j
      simp [X.diag,pow_two]
    rw [if_neg g,sub_zero,h.1 _ (Ne.symm g)]
    have p := X.pos_d (Ne.symm g)
    field_simp
  simp only [row,sum_sub_distrib,← mul_sum,X.rows,X.total,sum_ite_eq',mem_univ,if_true]
  ring

theorem StrongScreen.no_six_contacts (h : X.StrongScreen) (o : Site)
    (s : Finset Site) (hc : s.card = 6) (all : ∀ j ∈ s, X.d o j = 1) : False := by
  obtain ⟨z,dr⟩ := h.drawings o
  have c := dr.chart
  have p := X.pos_r o
  have rad (j) (hj : j ∈ s) : 11/25 ≤ ‖z j‖ / X.r o ∧ ‖z j‖ / X.r o ≤ 28/25 := by
    have t := all j hj
    have g := c.1 j (X.distinct t)
    rw [t,div_one] at g
    obtain ⟨l,u⟩ := radius (X.row_min o) (h.bounds.cap o) (X.row_min j) (h.window j).2
      (h.bounds.edge _ _ t) X.upper
    rw [← g] at l u
    exact ⟨(le_div_iff₀ p).mpr (le_of_sq_le_sq l (norm_nonneg _)),
      (div_le_iff₀ p).mpr (le_of_sq_le_sq u (by positivity))⟩
  have sep (i) (hi : i ∈ s) (j) (hj : j ∈ s) (ij : i ≠ j) : X.r o^2 ≤ ‖z i - z j‖^2 := by
    rw [c.2 i j (X.distinct (all i hi)) (X.distinct (all j hj)),all i hi,all j hj,
      one_mul,div_one]
    exact le_mul_of_one_le_right (sq_nonneg _) (X.floor _ _ ij)
  have lower := Annulus.moment s hc z p rad sep
  have upper : (∑ j ∈ s, ‖z j‖^2) ≤ X.r o * (X.S - X.r o) := by
    rw [← c.mass]
    calc
      _ = ∑ j ∈ s, X.d o j * ‖z j‖^2 := sum_congr rfl fun j hj => by rw [all j hj,one_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => by
        by_cases g : o = j
        · subst j; simp [X.diag]
        exact mul_nonneg (X.pos_d g).le (sq_nonneg _)
  have bad : X.r o * (X.S - X.r o) < (129/25)*X.r o^2 := by
    have e : X.S - X.r o < 129/25 * X.r o := by linarith only [(h.window o).1,X.upper]
    linarith only [mul_lt_mul_of_pos_left e p]
  exact bad.not_ge (lower.trans upper)

theorem StrongScreen.degree_cap (h : X.StrongScreen) (o : Site) :
    (univ.filter fun j => X.d o j = 1).card ≤ 5 := by
  by_contra! big
  obtain ⟨s,sub,card⟩ := exists_subset_card_eq (show 6 ≤ _ from big)
  exact h.no_six_contacts o s card fun j hj => (mem_filter.mp (sub hj)).2

end Stationary

theorem contact_degree_cap (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) (o : Site) :
    (univ.filter fun j => minor F o j = M ℂ 2 8).card ≤ 5 := by
  obtain ⟨X,_,eq,h⟩ := strong_structure F hf hm
  have p : 0 < M ℂ 2 8 := opt_pos
  apply le_trans _ (h.degree_cap o)
  apply card_le_card
  intro j hj
  have g := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _,mul_right_cancel₀ p.ne' ((eq o j).trans (g.trans (one_mul _).symm))⟩

end
end Eight
