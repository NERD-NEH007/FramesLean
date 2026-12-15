import Eight.Annulus

/-! Sum a separation bound around the circle, retaining the radial corrections. -/
namespace Eight.Annulus
noncomputable section
open Real Finset

def charge (x : ℝ) := π/6 + (33/200)*(43/50-x^2)

theorem gap {x y θ : ℝ} (xl : 11/25 ≤ x) (xu : x ≤ 28/25)
    (yl : 11/25 ≤ y) (yu : y ≤ 28/25) (pos : 0 ≤ θ)
    (dist : 1 ≤ x^2 + y^2 - 2*x*y*cos θ) :
    charge x + charge y ≤ θ := by
  let t := (33/200)*(43/25 - x^2 - y^2)
  have eq : charge x + charge y = π/3 + t := by unfold charge t; ring
  have ht : t ≤ 1/4 := by
    unfold t
    linarith only [pow_le_pow_left₀ (by norm_num) xl 2,pow_le_pow_left₀ (by norm_num) yl 2]
  have lt : -t ≤ 3/20 := by
    unfold t
    linarith only [pow_le_pow_left₀ (by linarith only [xl]) xu 2,
      pow_le_pow_left₀ (by linarith only [yl]) yu 2]
  rw [eq]
  by_contra! bad
  have cosle := cos_le_cos_of_nonneg_of_le_pi pos (by linarith only [ht,Real.two_le_pi]) bad.le
  have p : 0 ≤ 2*x*y := mul_nonneg (by linarith only [xl]) (by linarith only [yl])
  rcases le_total 0 t with h|h
  · have a := mul_le_mul_of_nonneg_left ((up h ht).trans cosle) p
    have b := chord (h := 33/200) (by norm_num) (by norm_num) xl xu yl yu
    unfold F at b
    unfold t at a
    linarith only [a,b,dist]
  have u := down (neg_nonneg.mpr h) lt
  rw [sub_neg_eq_add] at u
  have a := mul_le_mul_of_nonneg_left (u.trans cosle) p
  have b := chord (h := 33/250) (by norm_num) (by norm_num) xl xu yl yu
  unfold F at b
  unfold t at a
  linarith only [a,b,dist]

theorem arc (s : Finset Site) (f w : Site → ℝ) (ne : s.Nonempty)
    (d : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≤ f j → w i + w j ≤ f j - f i) :
    ∃ i ∈ s, ∃ j ∈ s, (i ≠ j ∨ s.card = 1) ∧
      2 * ∑ k ∈ s, w k ≤ f j - f i + w i + w j := by
  induction s using Finset.induction_on_min_value f with
  | empty => simp at ne
  | insert a s ha low ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      refine ⟨a,by simp,a,by simp,Or.inr (by simp),?_⟩
      simp
      linarith
    have sub : s ⊆ insert a s := subset_insert _ _
    obtain ⟨i,hi,j,hj,_,v⟩ := ih h (fun i hi j hj => d i (sub hi) j (sub hj))
    have atA := mem_insert_self a s
    have b := d a atA i (sub hi) (by rintro rfl; contradiction) (low i hi)
    refine ⟨a,atA,j,sub hj,Or.inl (by rintro rfl; contradiction),?_⟩
    rw [sum_insert ha]
    linarith only [v,b]

theorem circle (s : Finset Site) (hc : s.card = 6) (f w : Site → ℝ)
    (d : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ θ, 0 ≤ θ → cos θ = cos (f j - f i) →
      w i + w j ≤ θ)
    (bound : ∀ i j, f i < f j + 2 * π) : ∑ k ∈ s, w k ≤ π := by
  have ne : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi,j,hj,k,t⟩ := arc s f w ne
    (fun i hi j hj h u => d i hi j hj h _ (sub_nonneg.mpr u) rfl)
  have b := d j hj i hi (k.resolve_right (by omega)).symm (f i-f j+2*π)
    (by linarith only [bound j i]) (cos_add_two_pi _)
  linarith only [t,b]

theorem chord_id (x y : ℂ) : ‖x-y‖^2 =
    ‖x‖^2+‖y‖^2-2*‖x‖*‖y‖*cos (y.arg - x.arg) := by
  have t := norm_dot x y
  unfold rp at t
  rw [cos_sub]
  have a := Complex.norm_mul_cos_arg x
  have b := Complex.norm_mul_cos_arg y
  have c := Complex.norm_mul_sin_arg x
  have d := Complex.norm_mul_sin_arg y
  rw [← a,← b,← c,← d] at t
  linarith only [t]

theorem moment (s : Finset Site) (hc : s.card = 6) (z : Site → ℂ)
    {r : ℝ} (hr : 0 < r)
    (rad : ∀ i ∈ s, 11/25 ≤ ‖z i‖ / r ∧ ‖z i‖ / r ≤ 28/25)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r^2 ≤ ‖z i - z j‖^2) :
    (129/25)*r^2 ≤ ∑ i ∈ s, ‖z i‖^2 := by
  have h : (∑ i ∈ s, charge (‖z i‖ / r)) ≤ π := by
    apply circle s hc (fun i => (z i).arg) _ _ (fun i j => Complex.arg_lt_arg_add_two_pi _ _)
    intro i hi j hj ij θ pos eq
    apply gap (rad i hi).1 (rad i hi).2 (rad j hj).1 (rad j hj).2 pos
    have d := sep i hi j hj ij
    rw [chord_id] at d
    rw [eq]
    field_simp
    linarith only [d]
  simp only [charge,sum_add_distrib,sum_sub_distrib,← mul_sum,div_pow,← sum_div,
    sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat] at h
  have q : 129/25 ≤ (∑ i ∈ s, ‖z i‖^2)/r^2 := by linarith only [h]
  exact (le_div_iff₀ (sq_pos_of_pos hr)).mp q

end
end Eight.Annulus
