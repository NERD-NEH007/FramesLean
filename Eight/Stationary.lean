import Eight.Multipliers
import Eight.Project

/-! Scalar stationarity in raw readings. No graph classification is used. -/
namespace Eight
noncomputable section
open Finset Matrix FramesCeiling CeilingProof TwoRow

variable {f : Family} {a : Site → Site → ℝ}

theorem Stress.row (ha : Stress f a) (i : Site) :
    ∑ j, a i j = weight (f i) := by
  have e (j) : a i j * kick (f i) (f i) (f j) = a i j * opt := by
    by_cases h : a i j = 0
    · simp [h]
    · rw [kick_self,(ha.supported _ _ h).2]
  have h := ha.first i (f i)
  simp only [e, ← sum_mul,flow_self] at h
  exact mul_right_cancel₀ opt_pos.ne' (h.trans (mul_comm _ _))

theorem Stress.eqn (ha : Stress f a) (i k : Site) :
    (∑ j, a i j * (weight (f j)*readSq (f i) (f k)-weight (f i)*readSq (f j) (f k))) =
      2*opt*readSq (f i) (f k)-opt*weight (f i)*weight (f k) := by
  have e (j) : a i j * (weight (f j)*readSq (f i) (f k)-weight (f i)*readSq (f j) (f k)) =
      2*(a i j*kick (f i) (proj (f i) (f k)) (f j)) - a i j*(weight (f k)*opt) := by
    by_cases h : a i j = 0
    · simp [h]
    · have hh := kick_proj (f i) (f j) (f k)
      rw [(ha.supported _ _ h).2] at hh
      linear_combination -a i j * hh
  simp only [e,sum_sub_distrib,← mul_sum,← sum_mul,ha.first,ha.row,flow_proj]
  ring

theorem crude_delete (F : Mat 2 8) (hf : F * Fᴴ = 1) (floor : Floor F opt) (i : Site) :
    weight (colsOf F i) ≤ 1 - 105/4*opt := by
  let G := F.submatrix id i.succAbove
  have fl : Floor G opt := fun c => floor (c.trans (Fin.succAboveOrderEmb i))
  have hp := opt_pos.trans_le (floor_le_mass fl (by decide))
  obtain ⟨H,hh,hn⟩ := normalize_floor G fl hp
  have h := linear_bound.frame hh (div_nonneg opt_pos.le hp.le) hn
  norm_num [linear] at h
  have hu : opt / mass G ≤ 4/105 := by linarith
  have hu' := (div_le_iff₀ hp).mp hu
  have he : mass G = 1 - weight (colsOf F i) := by
    rw [deletion_mass F hf, energy, Fin.sum_univ_two]
    rfl
  linarith

structure Stationary where
  p : Site → V
  d : Site → Site → ℝ
  r : Site → ℝ
  a : Site → Site → ℝ
  S : ℝ
  coords : ∀ i j, D (p i) (p j) = d i j
  diag : ∀ i, d i i = 0
  floor : ∀ i j, i ≠ j → 1 ≤ d i j
  rows : ∀ i, ∑ j, d i j = r i
  total : ∑ i, r i = 2*S
  lower : 41 < S
  upper : S < 130/3
  cap : ∀ i, r i ≤ S-105/4
  symm : ∀ i j, a i j = a j i
  nn : ∀ i j, 0 ≤ a i j
  contact : ∀ i j, a i j ≠ 0 → d i j = 1
  load : ∀ i, ∑ j, a i j = r i
  equilibrium : ∀ i k, (∑ j, a i j * (r j*d i k-r i*d j k)) = 2*S*d i k-r i*r k

theorem stationary_of_matrix (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) :
    ∃ X : Stationary, X.S = 1/opt ∧ ∀ i j, X.d i j * opt = minor F i j := by
  let f := colsOf F
  have h : Optimal f := optimal_of_matrix F hf hm
  have hp := opt_pos
  obtain ⟨b,hb⟩ := stress_exists h
  obtain ⟨p,he,_⟩ := raw_coords F hf hp (Equiv.refl _)
  let d := fun i j => readSq (f i) (f j) / opt
  let r := fun i => weight (f i) / opt
  let l := fun i j => b i j / opt
  have eq (i j) : d i j * opt = minor F i j := (div_mul_cancel₀ _ hp.ne').trans (read_matrix F i j)
  have fl : Floor F opt := (floor_iff_pairs F opt).mpr h.2
  have bal (i k) : (∑ j, l i j * (r j*d i k-r i*d j k)) =
      2*(1/opt)*d i k-r i*r k := by
    apply mul_left_cancel₀ (show opt^3 ≠ 0 by positivity)
    rw [mul_sum]
    have e (j) : opt^3 * (l i j * (r j*d i k-r i*d j k)) =
        b i j*(weight (f j)*readSq (f i) (f k)-weight (f i)*readSq (f j) (f k)) := by
      unfold l r d
      field_simp
    simp only [e,hb.eqn]
    unfold r d
    field_simp
  refine ⟨⟨p,d,r,l,1/opt,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,bal⟩,rfl,eq⟩
  · intro i j
    exact mul_right_cancel₀ hp.ne' ((he i j).trans (eq i j).symm)
  · intro i
    simp [d,read_self]
  · intro i j hij
    exact (le_div_iff₀ hp).mpr (by rw [one_mul]; exact h.2 i j hij)
  · intro i
    simp only [d,r,← sum_div,f,row_wt F hf]
  · unfold r
    rw [← sum_div,show ∑ i, weight (f i) = 2 from h.1]
    ring
  · rw [lt_div_iff₀ hp]
    have hu : opt < 753/31250 := global_bounds.2
    linarith
  · rw [div_lt_iff₀ hp]
    have hl : (4-Real.sqrt 2)/112 ≤ opt := global_bounds.1
    have hh : Real.sqrt 2 < 283/200 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  · intro i
    unfold r f
    apply (div_le_iff₀ hp).mpr
    rw [sub_mul,div_mul_cancel₀ _ hp.ne']
    exact crude_delete F hf fl i
  · intro i j
    unfold l
    rw [hb.symm i j]
  · exact fun i j => div_nonneg (hb.nn i j) hp.le
  · intro i j ne
    have hij : b i j ≠ 0 := fun hz => ne (by simp [l,hz])
    exact div_eq_of_eq_mul hp.ne' (by rw [one_mul]; exact (hb.supported i j hij).2)
  · intro i
    simp only [l,← sum_div,hb.row,r]

end
end Eight
