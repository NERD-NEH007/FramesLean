import TwoRowOrder.Release

/-! Checks that must be able to fail, and satisfiability of the hypotheses. -/
namespace TwoRowOrder.Controls
open Matrix TwoRowOrder.Work

theorem least_tetra : least tetraFrame = 1 / 6 := by
  have := nonempty_emb (n := 4) (by norm_num)
  unfold least
  simp_rw [TwoRowOrder.Release.tetraFrame_spec.2]
  exact ciInf_const

/-- `least_le` with `8` in place of `16` is false, at `n = 4`. -/
theorem not_least_le_eight : ¬ ∀ (n : ℕ) (F : Matrix (Fin 2) (Fin n) ℂ), F ∈ parseval ℂ 2 n →
    least F ≤ 8 * ((n : ℝ) - 1) / (n : ℝ) ^ 4 := by
  intro h
  have := h 4 tetraFrame TwoRowOrder.Release.tetraFrame_spec.1
  rw [least_tetra] at this
  norm_num at this

theorem least_two_one : least ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 16 := by
  have := nonempty_emb (n := 2) le_rfl
  have : ∀ c : Fin 2 ↪o Fin 2, minor ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) c = 16 := by
    intro c
    have h : c 0 < c 1 := c.strictMono (by decide)
    have h0 : c 0 = 0 := by omega
    have h1 : c 1 = 1 := by omega
    rw [minor_pair, h0, h1]
    simp
    norm_num
  unfold least
  simp_rw [this]
  exact ciInf_const

/-- `least_le` without `hF` is false, at `n = 2`. -/
theorem not_least_le_without_hF : ¬ ∀ (n : ℕ) (F : Matrix (Fin 2) (Fin n) ℂ),
    least F ≤ 16 * ((n : ℝ) - 1) / (n : ℝ) ^ 4 := by
  intro h
  have := h 2 ((2 : ℂ) • 1)
  rw [least_two_one] at this
  norm_num at this

/-- `least_le_average` without `hF` is false, at `n = 2`. -/
theorem not_least_le_average_without_hF : ¬ ∀ (n : ℕ) (F : Matrix (Fin 2) (Fin n) ℂ),
    least F ≤ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  intro h
  have := h 2 ((2 : ℂ) • 1)
  rw [least_two_one] at this
  norm_num at this

/-- `sum_minors_through` without `hF` is false, at `n = 2`. -/
theorem not_sum_minors_through_without_hF : ¬ ∀ (n : ℕ) (F : Matrix (Fin 2) (Fin n) ℂ) (i : Fin n),
    ∑ j ∈ Finset.univ.erase i, ‖F 0 i * F 1 j - F 1 i * F 0 j‖ ^ 2 = energy (column F i) := by
  intro h
  have := h 2 ((2 : ℂ) • 1) 0
  rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton] at this
  simp [energy, column, Complex.normSq_apply] at this
  norm_num at this

theorem pole_unit : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by rw [dot3]; simp

/-- `cap_packing` without `hsep` is false: three times the same vector, `ρ i = π / 2`. -/
theorem not_cap_packing_without_hsep : ¬ ∀ (s : Finset (Fin 3)) (u : Fin 3 → Fin 3 → ℝ) (ρ : Fin 3 → ℝ),
    (∀ i ∈ s, u i ⬝ᵥ u i = 1) → (∀ i ∈ s, 0 ≤ ρ i ∧ ρ i ≤ Real.pi / 2) →
    ∑ i ∈ s, (1 - Real.cos (ρ i)) ≤ 2 := by
  intro h
  have := h Finset.univ (fun _ => ![0, 0, 1]) (fun _ => Real.pi / 2) (fun _ _ => pole_unit)
    (fun _ _ => ⟨by positivity, le_rfl⟩)
  simp at this
  norm_num at this

/-- `cap_packing` without `0 ≤ ρ i` is false: three times the same vector, `ρ i = -π / 2`. -/
theorem not_cap_packing_without_nonneg : ¬ ∀ (s : Finset (Fin 3)) (u : Fin 3 → Fin 3 → ℝ) (ρ : Fin 3 → ℝ),
    (∀ i ∈ s, u i ⬝ᵥ u i = 1) → (∀ i ∈ s, ρ i ≤ Real.pi / 2) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ i + ρ j ≤ Real.arccos (u i ⬝ᵥ u j)) →
    ∑ i ∈ s, (1 - Real.cos (ρ i)) ≤ 2 := by
  intro h
  have hpi := Real.pi_pos
  have := h Finset.univ (fun _ => ![0, 0, 1]) (fun _ => -(Real.pi / 2)) (fun _ _ => pole_unit)
    (fun _ _ => by linarith) (fun _ _ _ _ _ => by linarith [Real.arccos_nonneg ((![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1])])
  simp at this
  norm_num at this

/-- `cap_packing` without `hu` is false: `100` zero vectors, `ρ i = π / 4`. -/
theorem not_cap_packing_without_hu : ¬ ∀ (s : Finset (Fin 100)) (u : Fin 100 → Fin 3 → ℝ) (ρ : Fin 100 → ℝ),
    (∀ i ∈ s, 0 ≤ ρ i ∧ ρ i ≤ Real.pi / 2) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ i + ρ j ≤ Real.arccos (u i ⬝ᵥ u j)) →
    ∑ i ∈ s, (1 - Real.cos (ρ i)) ≤ 2 := by
  intro h
  have hpi := Real.pi_pos
  have := h Finset.univ (fun _ => 0) (fun _ => Real.pi / 4) (fun _ _ => ⟨by linarith, by linarith⟩)
    (fun _ _ _ _ _ => by rw [zero_dotProduct, Real.arccos_zero]; linarith)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Real.cos_pi_div_four, nsmul_eq_mul] at this
  have h2 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  push_cast at this
  linarith

theorem parseval_one_empty : parseval ℂ 2 1 = ∅ := by
  ext F
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hF
  obtain ⟨h1, h2⟩ := (TwoRowOrder.Release.mem_parseval_iff F).1 hF
  rw [Fin.sum_univ_one] at h1 h2
  have := TwoRowOrder.Release.bloch_dot_self (column F 0)
  rw [h1, h2] at this
  norm_num at this

theorem M_one : M 1 = 0 := by rw [M, parseval_one_empty, Set.image_empty, Real.sSup_empty]

/-- `M_bounds` at `n = 1` is false. -/
theorem not_M_bounds_one : ¬ (2 / ((1 : ℕ) : ℝ) ^ 3 ≤ M 1 ∧ M 1 ≤ 16 * (((1 : ℕ) : ℝ) - 1) / ((1 : ℕ) : ℝ) ^ 4) := by
  rw [M_one]; norm_num

/-- `exists_frame_ge` and `M_attained` at `n = 1` are false: there is no frame. -/
theorem not_exists_frame_one (P : Matrix (Fin 2) (Fin 1) ℂ → Prop) : ¬ ∃ F ∈ parseval ℂ 2 1, P F := by
  rw [parseval_one_empty]; simp

/-- `tetraFrame_spec` with `1 / 5` is false. -/
theorem not_tetraFrame_fifth :
    ¬ (tetraFrame ∈ parseval ℂ 2 4 ∧ ∀ c : Fin 2 ↪o Fin 4, minor tetraFrame c = 1 / 5) := by
  rintro ⟨-, h⟩
  obtain ⟨c⟩ := nonempty_emb (n := 4) (by norm_num)
  have := (h c).symm.trans (TwoRowOrder.Release.tetraFrame_spec.2 c)
  norm_num at this

/-- Two opposite unit vectors with `ρ i = π / 2` meet the hypotheses of `cap_packing`, with equality. -/
theorem cap_packing_satisfiable : ∃ (u : Fin 2 → Fin 3 → ℝ) (ρ : Fin 2 → ℝ),
    (∀ i ∈ Finset.univ, u i ⬝ᵥ u i = 1) ∧ (∀ i ∈ Finset.univ, 0 ≤ ρ i ∧ ρ i ≤ Real.pi / 2) ∧
    (∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, i ≠ j → ρ i + ρ j ≤ Real.arccos (u i ⬝ᵥ u j)) ∧
    ∑ i, (1 - Real.cos (ρ i)) = 2 := by
  refine ⟨![![0, 0, 1], ![0, 0, -1]], fun _ => Real.pi / 2, ?_, fun _ _ => ⟨by positivity, le_rfl⟩, ?_, ?_⟩
  · intro i _
    rw [dot3]; fin_cases i <;> simp
  · intro i _ j _ hij
    have : (![![0, 0, 1], ![0, 0, -1]] : Fin 2 → Fin 3 → ℝ) i ⬝ᵥ (![![0, 0, 1], ![0, 0, -1]] : Fin 2 → Fin 3 → ℝ) j = -1 := by
      rw [dot3]
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | simp
    rw [this, Real.arccos_neg_one]
    linarith
  · simp

/-- `tetraFrame` meets the hypothesis of `least_le`; its least squared minor is `1 / 6 ≤ 3 / 16`. -/
theorem least_le_satisfiable : tetraFrame ∈ parseval ℂ 2 4 ∧ least tetraFrame = 1 / 6 ∧
    (1 / 6 : ℝ) ≤ 16 * ((4 : ℝ) - 1) / (4 : ℝ) ^ 4 :=
  ⟨TwoRowOrder.Release.tetraFrame_spec.1, least_tetra, by norm_num⟩

end TwoRowOrder.Controls
