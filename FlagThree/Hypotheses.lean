import FlagThree.Controls

/-!
Which hypotheses are needed. `torus_invariant` at `σ` uses nothing about `d (σ 2)` and `e 2`; its other column phases, and the hypotheses of the
theorems on maximizers, cannot be dropped.
-/
namespace FlagThreeHypotheses
open Matrix FlagThree

/-- `torus_invariant` at `σ` without the hypotheses on `d (σ 2)` and `e 2`. -/
theorem torus_invariant_weaker (U : Matrix (Fin 3) (Fin 3) ℂ) (d e : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3))
    (hd : ∀ i, i ≠ σ 2 → ‖d i‖ = 1) (he : ∀ j, j ≠ 2 → ‖e j‖ = 1) :
    coord (Matrix.of fun i j => d i * U i j * e j) σ = coord U σ :=
  FlagThreeProof.torus_invariant_used U d e σ (hd _ (σ.injective.ne (by decide))) (hd _ (σ.injective.ne (by decide)))
    (he 0 (by decide)) (he 1 (by decide))

/-- A factor on one of the first two columns scales the coordinates. -/
theorem coord_columns (U : Matrix (Fin 3) (Fin 3) ℂ) (e : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) :
    coord (Matrix.of fun i j => (fun _ => 1 : Fin 3 → ℂ) i * U i j * e j) σ =
      Complex.normSq (e 0) ^ 2 * Complex.normSq (e 1) * coord U σ := by
  have hm : ∀ a b : Fin 3, 1 * U a 0 * e 0 * (1 * U b 1 * e 1) - 1 * U b 0 * e 0 * (1 * U a 1 * e 1) =
      e 0 * e 1 * (U a 0 * U b 1 - U b 0 * U a 1) := fun a b => by ring
  unfold coord p1 p2
  simp only [Matrix.of_apply]
  rw [hm]
  simp only [Complex.normSq_mul, Complex.normSq_one]
  ring

/-- The hypothesis is needed at the first column: `e = (2, 1, 1)`. -/
theorem torus_needs_e0 : coord (Matrix.of fun i j =>
    (fun _ => 1 : Fin 3 → ℂ) i * fourierMat i j * (![2, 1, 1] : Fin 3 → ℂ) j) 1 ≠ coord fourierMat 1 := by
  rw [coord_columns, FlagThreeProof.fourier_coord_proof]
  simp [Complex.normSq_ofNat]
  norm_num

/-- The hypothesis is needed at the second column: `e = (1, 2, 1)`. -/
theorem torus_needs_e1 : coord (Matrix.of fun i j =>
    (fun _ => 1 : Fin 3 → ℂ) i * fourierMat i j * (![1, 2, 1] : Fin 3 → ℂ) j) 1 ≠ coord fourierMat 1 := by
  rw [coord_columns, FlagThreeProof.fourier_coord_proof]
  simp [Complex.normSq_ofNat]
  norm_num

/-- `hU` is needed in `flat_of_max`, at `2 • fourierMat`. -/
theorem flat_needs_unitary : ¬ ∀ U : Matrix (Fin 3) (Fin 3) ℂ, (∀ σ : Equiv.Perm (Fin 3), 1 / 9 ≤ coord U σ) →
    ∀ i, Complex.normSq (U i 0) = 1 / 3 ∧ Complex.normSq (U i 2) = 1 / 3 := by
  intro h
  have h1 := (h ((2 : ℂ) • fourierMat) (fun σ => by rw [FlagThreeControls.two_fourier_coord]; norm_num) 0).1
  rw [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, FlagThreeProof.normSq_fourier, Complex.normSq_ofNat] at h1
  norm_num at h1

/-- `hU` is needed in `phases_of_max`, at `2 • fourierMat`: there `phase 0 = 4`. -/
theorem phases_needs_unitary : ¬ ∀ U : Matrix (Fin 3) (Fin 3) ℂ, (∀ σ : Equiv.Perm (Fin 3), 1 / 9 ≤ coord U σ) →
    ‖phase U 0‖ = 1 := by
  intro h
  have h1 := h ((2 : ℂ) • fourierMat) fun σ => by rw [FlagThreeControls.two_fourier_coord]; norm_num
  have h2 : phase ((2 : ℂ) • fourierMat) 0 = 4 := by
    have h0 := FlagThreeControls.phase_fourier.1
    unfold phase at h0 ⊢
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_ofNat]
    linear_combination 4 * h0
  rw [h2] at h1
  norm_num at h1

/-- `hmax` is needed in `phases_of_max`, at the identity: there `phase 0 = 0`. -/
theorem phases_needs_hmax : ¬ ∀ U ∈ unitaryGroup (Fin 3) ℂ, ‖phase U 0‖ = 1 := by
  intro h
  have h1 := h 1 (one_mem _)
  simp [phase] at h1

end FlagThreeHypotheses
