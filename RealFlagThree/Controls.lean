import RealFlagThree.Proof

/-!
Checks that must be able to fail: each hypothesis that carries weight is dropped and the result refuted, wrong
constants and wrong tie sets are refuted, and the hypotheses of `eq_case` are shown satisfiable.
-/
namespace RealFlagThree.Controls
open Matrix

/-! ### Dropping orthogonality -/

theorem coord_two_smul (U : Matrix (Fin 3) (Fin 3) ℝ) (σ : Equiv.Perm (Fin 3)) :
    coord ((2 : ℝ) • U) σ = 64 * coord U σ := by
  unfold coord
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

theorem two_smul_witness_ge (σ : Equiv.Perm (Fin 3)) : 4 ≤ coord ((2 : ℝ) • witness) σ := by
  rw [coord_two_smul]
  linarith [RealFlagThree.Proof.witnessTies_proved.1 σ]

/-- `exists_le` without `hU` is false. -/
theorem exists_le_needs_hU :
    ¬ ∀ U : Matrix (Fin 3) (Fin 3) ℝ, ∃ σ : Equiv.Perm (Fin 3), coord U σ ≤ 1 / 16 := by
  intro h
  obtain ⟨σ, hσ⟩ := h ((2 : ℝ) • witness)
  linarith [two_smul_witness_ge σ]

/-- The identity of `minor_identity` fails at `diag (2, 1, 1)`, `σ = 1`. -/
theorem minor_identity_diag_fails :
    ((Matrix.diagonal ![2, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) ((1 : Equiv.Perm (Fin 3)) 0) 0 *
        (Matrix.diagonal ![2, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) ((1 : Equiv.Perm (Fin 3)) 1) 1 -
      (Matrix.diagonal ![2, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) ((1 : Equiv.Perm (Fin 3)) 1) 0 *
        (Matrix.diagonal ![2, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) ((1 : Equiv.Perm (Fin 3)) 0) 1) ^ 2 ≠
      (Matrix.diagonal ![2, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) ((1 : Equiv.Perm (Fin 3)) 2) 2 ^ 2 := by
  simp
  norm_num

/-- `minor_identity` without `hU` is false. -/
theorem minor_identity_needs_hU :
    ¬ ∀ (U : Matrix (Fin 3) (Fin 3) ℝ) (σ : Equiv.Perm (Fin 3)),
      (U (σ 0) 0 * U (σ 1) 1 - U (σ 1) 0 * U (σ 0) 1) ^ 2 = U (σ 2) 2 ^ 2 :=
  fun h => minor_identity_diag_fails (h (Matrix.diagonal ![2, 1, 1]) 1)

/-- `eq_case` without `hU` is false. -/
theorem eq_case_needs_hU :
    ¬ ∀ U : Matrix (Fin 3) (Fin 3) ℝ, (∀ σ : Equiv.Perm (Fin 3), 1 / 16 ≤ coord U σ) →
      ∃ k : Fin 3, U k 0 ^ 2 = 1 / 2 ∧ U k 2 ^ 2 = 1 / 2 ∧
        ∀ i, i ≠ k → U i 0 ^ 2 = 1 / 4 ∧ U i 2 ^ 2 = 1 / 4 := by
  intro h
  obtain ⟨k, h0, _, _⟩ := h ((2 : ℝ) • witness) fun σ => by linarith [two_smul_witness_ge σ]
  obtain ⟨p, _, q⟩ := RealFlagThree.Proof.witness_pattern
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow] at h0
  by_cases hk : k = 2
  · subst hk; rw [p] at h0; norm_num at h0
  · rw [(q k hk).1] at h0; norm_num at h0

/-- `max_two_ties` without `hU` is false. -/
theorem max_two_ties_needs_hU :
    ¬ ∀ U : Matrix (Fin 3) (Fin 3) ℝ, (∀ σ : Equiv.Perm (Fin 3), 1 / 16 ≤ coord U σ) →
      {σ : Equiv.Perm (Fin 3) | coord U σ = 1 / 16}.ncard = 2 := by
  intro h
  have h2 := h ((2 : ℝ) • witness) fun σ => by linarith [two_smul_witness_ge σ]
  have he : {σ : Equiv.Perm (Fin 3) | coord ((2 : ℝ) • witness) σ = 1 / 16} = ∅ := by
    ext σ
    rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hσ
    linarith [two_smul_witness_ge σ]
  rw [he, Set.ncard_empty] at h2
  exact absurd h2 (by norm_num)

/-! ### Dropping maximality -/

theorem coord_one_ne (σ : Equiv.Perm (Fin 3)) : coord (1 : Matrix (Fin 3) (Fin 3) ℝ) σ ≠ 1 / 16 := by
  rw [RealFlagThree.Proof.coord_eq (one_mem _)]
  simp only [Matrix.one_apply]
  split_ifs <;> norm_num

/-- `eq_case` without `hmax` is false: `U = 1`. -/
theorem eq_case_needs_hmax :
    ¬ ∀ U ∈ orthogonalGroup (Fin 3) ℝ,
      ∃ k : Fin 3, U k 0 ^ 2 = 1 / 2 ∧ U k 2 ^ 2 = 1 / 2 ∧
        ∀ i, i ≠ k → U i 0 ^ 2 = 1 / 4 ∧ U i 2 ^ 2 = 1 / 4 := by
  intro h
  obtain ⟨k, h0, _, _⟩ := h 1 (one_mem _)
  rw [Matrix.one_apply] at h0
  split_ifs at h0 <;> norm_num at h0

/-- `max_two_ties` without `hmax` is false: `U = 1`. -/
theorem max_two_ties_needs_hmax :
    ¬ ∀ U ∈ orthogonalGroup (Fin 3) ℝ, {σ : Equiv.Perm (Fin 3) | coord U σ = 1 / 16}.ncard = 2 := by
  intro h
  have h2 := h 1 (one_mem _)
  have he : {σ : Equiv.Perm (Fin 3) | coord (1 : Matrix (Fin 3) (Fin 3) ℝ) σ = 1 / 16} = ∅ := by
    ext σ
    rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact coord_one_ne σ
  rw [he, Set.ncard_empty] at h2
  exact absurd h2 (by norm_num)

/-! ### Wrong constants and wrong sets -/

/-- `value` with `1 / 9` in place of `1 / 16` is false. -/
theorem value_ninth_false :
    ¬ IsGreatest {m : ℝ | ∃ U ∈ orthogonalGroup (Fin 3) ℝ, ∀ σ : Equiv.Perm (Fin 3), m ≤ coord U σ} (1 / 9) := by
  intro h
  have := RealFlagThree.Proof.value_proved.2 h.1
  norm_num at this

/-- A third tie at `witness` is false. -/
theorem witness_three_ties_false :
    {σ : Equiv.Perm (Fin 3) | coord witness σ = 1 / 16} ≠ {tieA, tieB, 1} := by
  intro h
  have h1 : (1 : Equiv.Perm (Fin 3)) ∈ {σ : Equiv.Perm (Fin 3) | coord witness σ = 1 / 16} := by
    rw [h]; simp
  rw [Set.mem_ofPred_eq, RealFlagThree.Proof.coord_witness, if_neg (by decide)] at h1
  norm_num at h1

/-- The columns of a maximizer are not flat. -/
theorem witness_not_flat : witness 2 0 ^ 2 = 1 / 2 ∧ witness 2 0 ^ 2 ≠ 1 / 3 := by
  refine ⟨RealFlagThree.Proof.witness_pattern.1, ?_⟩
  rw [RealFlagThree.Proof.witness_pattern.1]
  norm_num

/-- At the maximizer the tie product is `1 / 256`, below its largest value `1 / 16`. -/
theorem witness_tie_product : coord witness tieA * coord witness tieB = 1 / 256 := by
  rw [RealFlagThree.Proof.coord_witness, RealFlagThree.Proof.coord_witness, if_pos (by decide), if_pos (by decide)]
  norm_num

/-! ### The hypotheses are satisfiable -/

/-- The hypotheses of `eq_case` (and of `max_two_ties`) hold for `witness`. -/
theorem eq_case_hypotheses_satisfiable :
    witness ∈ orthogonalGroup (Fin 3) ℝ ∧ ∀ σ : Equiv.Perm (Fin 3), 1 / 16 ≤ coord witness σ :=
  ⟨RealFlagThree.Proof.witnessMem_proved, RealFlagThree.Proof.witnessTies_proved.1⟩

end RealFlagThree.Controls
