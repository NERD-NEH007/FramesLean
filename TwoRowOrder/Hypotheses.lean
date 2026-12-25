import TwoRowOrder.ProofSup

/-! `ρ i ≤ π / 2` is not needed in `cap_packing`: a proof without it. Not part of the release. -/
namespace TwoRowOrder.Hypotheses
open Matrix MeasureTheory Set TwoRowOrder.Work

/-- A closed disk of squared radius `s` in the plane has area `π s`. -/
theorem volume_closed_disk {s : ℝ} (hs : 0 ≤ s) :
    volume {p : Fin 2 → ℝ | p 0 ^ 2 + p 1 ^ 2 ≤ s} = ENNReal.ofReal (Real.pi * s) := by
  have h : (@WithLp.toLp 2 (Fin 2 → ℝ)) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (√s)
      = {p : Fin 2 → ℝ | p 0 ^ 2 + p 1 ^ 2 ≤ s} := by
    ext p
    rw [mem_preimage, mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg _) hs, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    rfl
  rw [← h, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
    EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hs,
    ← ENNReal.ofReal_mul hs, mul_comm]

/-- The volume of a cone of half-angle more than a right angle. -/
theorem volume_cone_ge_neg (u : E3) (hu : ‖u‖ = 1) {c : ℝ} (h0 : c < 0) (h1 : -1 ≤ c) :
    ENNReal.ofReal (2 * Real.pi / 3 * (1 - c)) ≤ volume (cone u c) := by
  have hpi := Real.pi_pos
  have hpole : ‖pole‖ = 1 := by
    have := norm_toLp_sq ![0, 0, 1]
    change ‖pole‖ ^ 2 = _ at this
    rw [← Real.sqrt_sq (norm_nonneg pole), this]; simp
  rw [volume_cone_eq u pole c (hu.trans hpole.symm), volume_cone_pole]
  set S : ℝ → Set (Fin 2 → ℝ) := fun y =>
    {p | p 0 ^ 2 + p 1 ^ 2 + y ^ 2 < 1 ∧ c * √(p 0 ^ 2 + p 1 ^ 2 + y ^ 2) < y} with hS
  set g₁ : ℝ → ℝ := fun y => Real.pi * (1 - y ^ 2 / c ^ 2) with hg₁
  set g₂ : ℝ → ℝ := fun y => Real.pi * (1 - y ^ 2) with hg₂
  have hc0 : c ≠ 0 := h0.ne
  have hc2 : 0 < c ^ 2 := by positivity
  have hc1 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hy2 : ∀ y ∈ Ioc c 0, y ^ 2 ≤ c ^ 2 := by
    rintro y ⟨hyc, hy0⟩; nlinarith
  have i₁ : ∀ y ∈ Ioc c 0, ENNReal.ofReal (g₁ y) ≤ volume (S y) := by
    intro y hy
    have hyc := hy2 y hy
    have hr : 0 ≤ y ^ 2 * ((1 - c ^ 2) / c ^ 2) := by positivity
    have e : g₁ y = Real.pi * (1 - y ^ 2) - Real.pi * (y ^ 2 * ((1 - c ^ 2) / c ^ 2)) := by
      rw [hg₁]; field_simp; ring
    rw [e, ENNReal.ofReal_sub _ (by positivity), ← volume_disk (by nlinarith), ← volume_closed_disk hr]
    refine le_measure_sdiff.trans (measure_mono fun p hp => ?_)
    simp only [mem_sdiff, mem_ofPred_eq, not_le] at hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [mul_div_assoc', div_lt_iff₀ hc2] at hp2
    refine ⟨by linarith, ?_⟩
    have k : (-y) ^ 2 < (-c * √(p 0 ^ 2 + p 1 ^ 2 + y ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    have := lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) k
    linarith
  have i₂ : ∀ y ∈ Ioc 0 1, ENNReal.ofReal (g₂ y) ≤ volume (S y) := by
    rintro y ⟨hy0, hy1⟩
    rw [hg₂, ← volume_disk (by nlinarith)]
    refine measure_mono fun p hp => ?_
    simp only [mem_ofPred_eq] at hp
    exact ⟨by linarith, (mul_nonpos_of_nonpos_of_nonneg h0.le (Real.sqrt_nonneg _)).trans_lt hy0⟩
  have v₁ : ∫ y in c..0, g₁ y = Real.pi * (-(2 * c) / 3) := by
    rw [hg₁]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by
      exact ((continuous_pow 2).div_const _).intervalIntegrable _ _), intervalIntegral.integral_div, integral_pow]

    simp; field_simp; ring
  have v₂ : ∫ y in (0 : ℝ)..1, g₂ y = Real.pi * (2 / 3) := by
    rw [hg₂]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by
      exact (continuous_pow 2).intervalIntegrable _ _), integral_pow]
    simp; norm_num
  calc ENNReal.ofReal (2 * Real.pi / 3 * (1 - c))
      = ENNReal.ofReal (∫ y in c..0, g₁ y) + ENNReal.ofReal (∫ y in (0 : ℝ)..1, g₂ y) := by
        rw [v₁, v₂, ← ENNReal.ofReal_add]
        · congr 1; ring
        · exact mul_nonneg hpi.le (by linarith)
        · positivity
    _ = (∫⁻ y in Ioc c 0, ENNReal.ofReal (g₁ y)) + ∫⁻ y in Ioc 0 1, ENNReal.ofReal (g₂ y) := by
        rw [lintegral_area h0.le g₁ (by fun_prop) (fun y hy => mul_nonneg hpi.le (by
            have := (div_le_one hc2).2 (hy2 y hy); linarith)),
          lintegral_area zero_le_one g₂ (by fun_prop) (fun y hy => mul_nonneg hpi.le (by nlinarith [hy.1, hy.2]))]
    _ ≤ (∫⁻ y in Ioc c 0, volume (S y)) + ∫⁻ y in Ioc 0 1, volume (S y) :=
        add_le_add (setLIntegral_mono' measurableSet_Ioc i₁) (setLIntegral_mono' measurableSet_Ioc i₂)
    _ = ∫⁻ y in Ioc c 0 ∪ Ioc 0 1, volume (S y) :=
        (lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)).symm
    _ ≤ ∫⁻ y, volume (S y) := setLIntegral_le_lintegral _ _

/-- `cap_packing` without the hypothesis `ρ i ≤ π / 2`. -/
theorem cap_packing_without_upper {ι : Type*} (s : Finset ι) (u : ι → Fin 3 → ℝ) (ρ : ι → ℝ)
    (hu : ∀ i ∈ s, u i ⬝ᵥ u i = 1) (hρ : ∀ i ∈ s, 0 ≤ ρ i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ i + ρ j ≤ Real.arccos (u i ⬝ᵥ u j)) :
    ∑ i ∈ s, (1 - Real.cos (ρ i)) ≤ 2 := by
  refine packing_of_volume s u ρ hu hρ hsep fun i hi => ?_
  rcases le_or_gt 0 (Real.cos (ρ i)) with hc | hc
  · exact volume_cone_ge _ (norm_toLp_eq_one (hu i hi)) hc (Real.cos_le_one _)
  · exact volume_cone_ge_neg _ (norm_toLp_eq_one (hu i hi)) hc (Real.neg_one_le_cos _)

end TwoRowOrder.Hypotheses
