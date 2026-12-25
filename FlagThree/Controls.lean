import FlagThree.Proof

/-!
Checks that must be able to fail: each pinned theorem with one hypothesis removed, or one value changed, is false.
-/
namespace FlagThreeControls
open Matrix FlagThree

/-- The set in `FlagThree.value`. -/
abbrev floors : Set ℝ := {m : ℝ | ∃ U ∈ unitaryGroup (Fin 3) ℂ, ∀ σ : Equiv.Perm (Fin 3), m ≤ coord U σ}

/-- Scaling by `t` multiplies every coordinate by `|t| ^ 6`. -/
theorem coord_smul (t : ℂ) (U : Matrix (Fin 3) (Fin 3) ℂ) (σ : Equiv.Perm (Fin 3)) :
    coord (t • U) σ = Complex.normSq t ^ 3 * coord U σ := by
  have hm : ∀ a b : Fin 3, t * U a 0 * (t * U b 1) - t * U b 0 * (t * U a 1) =
      t * t * (U a 0 * U b 1 - U b 0 * U a 1) := fun a b => by ring
  unfold coord p1 p2
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [hm]
  simp only [Complex.normSq_mul]
  ring

theorem two_fourier_coord (σ : Equiv.Perm (Fin 3)) : coord ((2 : ℂ) • fourierMat) σ = 64 / 9 := by
  rw [coord_smul, FlagThreeProof.fourier_coord_proof, Complex.normSq_ofNat]
  norm_num

/-- `exists_le` without `hU` is false, at `2 • fourierMat`. -/
theorem exists_le_needs_unitary : ¬ ∀ U : Matrix (Fin 3) (Fin 3) ℂ, ∃ σ : Equiv.Perm (Fin 3), coord U σ ≤ 1 / 9 := by
  intro h
  obtain ⟨σ, hσ⟩ := h ((2 : ℂ) • fourierMat)
  rw [two_fourier_coord] at hσ
  norm_num at hσ

/-- The two sides of `minor_identity` at `diag (2, 1, 1)` and `σ = 1`. -/
theorem diag_values :
    p2 (Matrix.diagonal ![2, 1, 1]) ((1 : Equiv.Perm (Fin 3)) 0) ((1 : Equiv.Perm (Fin 3)) 1) = 4 ∧
      Complex.normSq ((Matrix.diagonal ![2, 1, 1] : Matrix (Fin 3) (Fin 3) ℂ) ((1 : Equiv.Perm (Fin 3)) 2) 2) = 1 := by
  constructor
  · simp [p2, Complex.normSq_ofNat]
    norm_num
  · simp

/-- `minor_identity` without `hU` is false. -/
theorem minor_identity_needs_unitary : ¬ ∀ (U : Matrix (Fin 3) (Fin 3) ℂ) (σ : Equiv.Perm (Fin 3)),
    p2 U (σ 0) (σ 1) = Complex.normSq (U (σ 2) 2) := by
  intro h
  have h1 := h (Matrix.diagonal ![2, 1, 1]) 1
  rw [diag_values.1, diag_values.2] at h1
  norm_num at h1

/-- `value` with `1 / 8` is false. -/
theorem value_not_eighth :
    ¬ IsGreatest {m : ℝ | ∃ U ∈ unitaryGroup (Fin 3) ℂ, ∀ σ : Equiv.Perm (Fin 3), m ≤ coord U σ} (1 / 8) := by
  rintro ⟨⟨U, hU, h⟩, -⟩
  obtain ⟨σ, hσ⟩ := FlagThreeProof.exists_le_proof U hU
  have := (h σ).trans hσ
  norm_num at this

/-- `value` with the smaller `1 / 10` is false too. -/
theorem value_not_tenth : ¬ IsGreatest floors (1 / 10) := by
  intro h
  have := h.2 FlagThreeProof.value_proof.1
  norm_num at this

/-! ### The two phase patterns -/

theorem om_ne : om ≠ om ^ 2 := by
  intro h
  rw [FlagThreeProof.om_sq] at h
  have h2 := congrArg Complex.im h
  simp only [om, Complex.conj_im] at h2
  have := Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)
  linarith

theorem phase_fourier : phase fourierMat 0 = 1 ∧ phase fourierMat 1 = om ^ 2 ∧ phase fourierMat 2 = om := by
  obtain ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, h20, h21, h22⟩ := FlagThreeProof.fourier_entries
  have hs := FlagThreeProof.s_mul
  unfold phase
  rw [h00, h02, h10, h12, h20, h22, FlagThreeProof.s_conj]
  exact ⟨by linear_combination 3 * hs, by linear_combination 3 * om ^ 2 * hs, by linear_combination 3 * om * hs⟩

theorem phase_conj (U : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) :
    phase (U.map (starRingEnd ℂ)) i = (starRingEnd ℂ) (phase U i) := by
  unfold phase
  rw [Matrix.map_apply, Matrix.map_apply, map_mul, map_mul, map_ofNat]

theorem phase_conj_fourier : phase (fourierMat.map (starRingEnd ℂ)) 0 = 1 ∧
    phase (fourierMat.map (starRingEnd ℂ)) 1 = om ∧ phase (fourierMat.map (starRingEnd ℂ)) 2 = om ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := phase_fourier
  rw [phase_conj, phase_conj, phase_conj, h0, h1, h2, map_one, FlagThreeProof.om_sq_conj, ← FlagThreeProof.om_sq]
  exact ⟨rfl, rfl, rfl⟩

/-- The hypotheses of `flat_of_max` and `phases_of_max` hold for the Fourier matrix. -/
theorem max_satisfiable :
    fourierMat ∈ unitaryGroup (Fin 3) ℂ ∧ ∀ σ : Equiv.Perm (Fin 3), 1 / 9 ≤ coord fourierMat σ :=
  ⟨FlagThreeProof.fourier_mem_proof, fun σ => (FlagThreeProof.fourier_coord_proof σ).ge⟩

/-- `phases_of_max` with only the first alternative is false, at `fourierMat`. -/
theorem first_pattern_fails :
    ¬ (phase fourierMat 1 = phase fourierMat 0 * om ∧ phase fourierMat 2 = phase fourierMat 0 * om ^ 2) := by
  obtain ⟨h0, h1, -⟩ := phase_fourier
  rintro ⟨h, -⟩
  rw [h0, h1, one_mul] at h
  exact om_ne h.symm

theorem first_only_false : ¬ ∀ U ∈ unitaryGroup (Fin 3) ℂ, (∀ σ : Equiv.Perm (Fin 3), 1 / 9 ≤ coord U σ) →
    ‖phase U 0‖ = 1 ∧ (phase U 1 = phase U 0 * om ∧ phase U 2 = phase U 0 * om ^ 2) :=
  fun h => first_pattern_fails (h _ max_satisfiable.1 max_satisfiable.2).2

/-- `phases_of_max` with only the second alternative is false, at the conjugate. -/
theorem second_pattern_fails :
    ¬ (phase (fourierMat.map (starRingEnd ℂ)) 1 = phase (fourierMat.map (starRingEnd ℂ)) 0 * om ^ 2 ∧
      phase (fourierMat.map (starRingEnd ℂ)) 2 = phase (fourierMat.map (starRingEnd ℂ)) 0 * om) := by
  obtain ⟨h0, h1, -⟩ := phase_conj_fourier
  rintro ⟨h, -⟩
  rw [h0, h1, one_mul] at h
  exact om_ne h

theorem second_only_false : ¬ ∀ U ∈ unitaryGroup (Fin 3) ℂ, (∀ σ : Equiv.Perm (Fin 3), 1 / 9 ≤ coord U σ) →
    ‖phase U 0‖ = 1 ∧ (phase U 1 = phase U 0 * om ^ 2 ∧ phase U 2 = phase U 0 * om) :=
  fun h => second_pattern_fails
    (h _ (FlagThreeProof.conj_fourier_proof 1).1 fun σ => (FlagThreeProof.conj_fourier_proof σ).2.ge).2

/-! ### The other hypotheses -/

/-- `torus_invariant` without `hd` is false: `d = 2`, `e = 1`, `fourierMat`, `σ = 1`. -/
theorem torus_needs_hd :
    coord (Matrix.of fun i j => (fun _ => 2 : Fin 3 → ℂ) i * fourierMat i j * (fun _ => 1 : Fin 3 → ℂ) j) 1 ≠
      coord fourierMat 1 := by
  have h : (Matrix.of fun i j => (fun _ => 2 : Fin 3 → ℂ) i * fourierMat i j * (fun _ => 1 : Fin 3 → ℂ) j) =
      (2 : ℂ) • fourierMat := by
    ext i j
    simp
  rw [h, two_fourier_coord, FlagThreeProof.fourier_coord_proof]
  norm_num

/-- `flat_of_max` without `hmax` is false, at the identity. -/
theorem flat_needs_hmax : ¬ ∀ U ∈ unitaryGroup (Fin 3) ℂ,
    ∀ i, Complex.normSq (U i 0) = 1 / 3 ∧ Complex.normSq (U i 2) = 1 / 3 := by
  intro h
  have h1 := (h 1 (one_mem _) 0).1
  simp at h1

end FlagThreeControls
