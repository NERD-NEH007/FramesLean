import TwoRowOrder.ProofAlgebra
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Push

/-! Disjoint caps: the volume of a cone in the unit ball, by slices, and the packing inequality. -/
namespace TwoRowOrder.Work
open Matrix MeasureTheory Set

/-- Space with its Euclidean norm. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The open cone in the unit ball around `u`, of points at an angle to `u` whose cosine is more than `c`. -/
def cone (u : E3) (c : ℝ) : Set E3 := {x | ‖x‖ < 1 ∧ c * ‖x‖ < inner ℝ u x}

theorem isOpen_cone (u : E3) (c : ℝ) : IsOpen (cone u c) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_const.mul continuous_norm) (continuous_const.inner continuous_id))

/-- All cones with the same `c` around unit vectors have the same volume. -/
theorem volume_cone_eq (u v : E3) (c : ℝ) (h : ‖u‖ = ‖v‖) : volume (cone u c) = volume (cone v c) := by
  set r := Submodule.reflection (Submodule.span ℝ {u - v})ᗮ with hr
  have hrv : r u = v := Submodule.reflection_sub h
  have : cone u c = r ⁻¹' cone v c := by
    ext x
    simp only [cone, mem_ofPred_eq, mem_preimage, LinearIsometryEquiv.norm_map]
    rw [← hrv, LinearIsometryEquiv.inner_map_map]
  rw [this]
  exact r.measurePreserving.measure_preimage (isOpen_cone v c).measurableSet.nullMeasurableSet

/-- The third basis vector. -/
noncomputable def pole : E3 := WithLp.toLp 2 ![0, 0, 1]

theorem norm_toLp_sq (x : Fin 3 → ℝ) : ‖(WithLp.toLp 2 x : E3)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem inner_pole (x : Fin 3 → ℝ) : inner ℝ pole (WithLp.toLp 2 x) = x 2 := by
  rw [pole, EuclideanSpace.inner_toLp_toLp, dot3]; simp

/-- A disk of squared radius `s` in the plane has area `π s`. -/
theorem volume_disk {s : ℝ} (hs : 0 ≤ s) :
    volume {p : Fin 2 → ℝ | p 0 ^ 2 + p 1 ^ 2 < s} = ENNReal.ofReal (Real.pi * s) := by
  have h : (@WithLp.toLp 2 (Fin 2 → ℝ)) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (√s)
      = {p : Fin 2 → ℝ | p 0 ^ 2 + p 1 ^ 2 < s} := by
    ext p
    rw [mem_preimage, mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    rfl
  rw [← h, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage measurableSet_ball.nullMeasurableSet,
    EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hs,
    ← ENNReal.ofReal_mul hs, mul_comm]

/-- The volume of the cone around the pole is the integral of the areas of its slices. -/
theorem volume_cone_pole (c : ℝ) : volume (cone pole c) =
    ∫⁻ y : ℝ, volume {p : Fin 2 → ℝ | p 0 ^ 2 + p 1 ^ 2 + y ^ 2 < 1 ∧ c * √(p 0 ^ 2 + p 1 ^ 2 + y ^ 2) < y} := by
  have hm : MeasurableSet (cone pole c) := (isOpen_cone _ c).measurableSet
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage hm.nullMeasurableSet]
  have hm' : MeasurableSet ((@WithLp.toLp 2 (Fin 3 → ℝ)) ⁻¹' cone pole c) :=
    (PiLp.volume_preserving_toLp (Fin 3)).measurable hm
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  rw [← hp.measure_preimage hm'.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply (hp.measurable hm')]
  refine lintegral_congr fun y => ?_
  congr 1
  ext p
  have e0 : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm (y, p)) 0 = p 0 := rfl
  have e1 : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm (y, p)) 1 = p 1 := rfl
  have e2 : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm (y, p)) 2 = y := rfl
  simp only [mem_preimage, cone, mem_ofPred_eq]
  rw [inner_pole, e2, ← Real.sqrt_sq (norm_nonneg _), norm_toLp_sq, e0, e1, e2, Real.sqrt_lt' one_pos, one_pow]

/-- The integral of a nonnegative polynomial area over an interval, as a lower integral. -/
theorem lintegral_area {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) (hg : Continuous g) (h0 : ∀ y ∈ Ioc a b, 0 ≤ g y) :
    ∫⁻ y in Ioc a b, ENNReal.ofReal (g y) = ENNReal.ofReal (∫ y in a..b, g y) := by
  rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal]
  · exact (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall h0)

/-- The volume of a cone of half-angle at most a right angle. -/
theorem volume_cone_ge (u : E3) (hu : ‖u‖ = 1) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ENNReal.ofReal (2 * Real.pi / 3 * (1 - c)) ≤ volume (cone u c) := by
  have hpi := Real.pi_pos
  have hpole : ‖pole‖ = 1 := by
    have := norm_toLp_sq ![0, 0, 1]
    change ‖pole‖ ^ 2 = _ at this
    rw [← Real.sqrt_sq (norm_nonneg pole), this]; simp
  rw [volume_cone_eq u pole c (hu.trans hpole.symm), volume_cone_pole]
  set S : ℝ → Set (Fin 2 → ℝ) := fun y =>
    {p | p 0 ^ 2 + p 1 ^ 2 + y ^ 2 < 1 ∧ c * √(p 0 ^ 2 + p 1 ^ 2 + y ^ 2) < y} with hS
  set g₁ : ℝ → ℝ := fun y => Real.pi * (y ^ 2 * ((1 - c ^ 2) / c ^ 2)) with hg₁
  set g₂ : ℝ → ℝ := fun y => Real.pi * (1 - y ^ 2) with hg₂
  have hc1 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have i₁ : ∀ y ∈ Ioc 0 c, ENNReal.ofReal (g₁ y) ≤ volume (S y) := by
    rintro y ⟨hy0, hyc⟩
    have hc0 : 0 < c := hy0.trans_le hyc
    rw [hg₁, ← volume_disk (by positivity)]
    refine measure_mono fun p hp => ?_
    simp only [mem_ofPred_eq] at hp
    rw [mul_div_assoc', lt_div_iff₀ (by positivity)] at hp
    have hyc2 : y ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hy0.le hyc 2
    have k : c ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + y ^ 2) < y ^ 2 := by linarith
    refine ⟨?_, ?_⟩
    · by_contra hh; push Not at hh; nlinarith [sq_nonneg c]
    · have : (c * √(p 0 ^ 2 + p 1 ^ 2 + y ^ 2)) ^ 2 < y ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; exact k
      exact lt_of_pow_lt_pow_left₀ 2 hy0.le this
  have i₂ : ∀ y ∈ Ioc c 1, ENNReal.ofReal (g₂ y) ≤ volume (S y) := by
    rintro y ⟨hyc, hy1⟩
    have hy0 : 0 < y := h0.trans_lt hyc
    rw [hg₂, ← volume_disk (by nlinarith)]
    refine measure_mono fun p hp => ?_
    simp only [mem_ofPred_eq] at hp
    refine ⟨by linarith, ?_⟩
    have : √(p 0 ^ 2 + p 1 ^ 2 + y ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    nlinarith
  have v₁ : ∫ y in (0 : ℝ)..c, g₁ y = Real.pi * (c * (1 - c ^ 2) / 3) := by
    rw [hg₁]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, integral_pow]
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · norm_num; field_simp
  have v₂ : ∫ y in c..1, g₂ y = Real.pi * (2 / 3 - c + c ^ 3 / 3) := by
    rw [hg₂]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by
      exact (continuous_pow 2).intervalIntegrable _ _), integral_pow]
    simp; ring
  calc ENNReal.ofReal (2 * Real.pi / 3 * (1 - c))
      = ENNReal.ofReal (∫ y in (0 : ℝ)..c, g₁ y) + ENNReal.ofReal (∫ y in c..1, g₂ y) := by
        rw [v₁, v₂, ← ENNReal.ofReal_add]
        · congr 1; ring
        · positivity
        · have : 0 ≤ (1 - c) ^ 2 * (2 + c) := by positivity
          exact mul_nonneg hpi.le (by nlinarith)
    _ = (∫⁻ y in Ioc 0 c, ENNReal.ofReal (g₁ y)) + ∫⁻ y in Ioc c 1, ENNReal.ofReal (g₂ y) := by
        rw [lintegral_area h0 g₁ (by fun_prop) (fun y _ => by positivity),
          lintegral_area h1 g₂ (by fun_prop) (fun y hy => mul_nonneg hpi.le (by nlinarith [hy.1, hy.2]))]
    _ ≤ (∫⁻ y in Ioc 0 c, volume (S y)) + ∫⁻ y in Ioc c 1, volume (S y) :=
        add_le_add (setLIntegral_mono' measurableSet_Ioc i₁) (setLIntegral_mono' measurableSet_Ioc i₂)
    _ = ∫⁻ y in Ioc 0 c ∪ Ioc c 1, volume (S y) :=
        (lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)).symm
    _ ≤ ∫⁻ y, volume (S y) := setLIntegral_le_lintegral _ _

/-- Points of the cone are at an angle less than `ρ` to its axis. -/
theorem angle_lt_of_mem {u x : E3} {ρ : ℝ} (hu : ‖u‖ = 1) (h0 : 0 ≤ ρ)
    (hx : x ∈ cone u (Real.cos ρ)) : InnerProductGeometry.angle u x < ρ := by
  have h := hx.2
  rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm u x, hu, one_mul] at h
  have hc : Real.cos ρ < Real.cos (InnerProductGeometry.angle u x) := lt_of_mul_lt_mul_right h (norm_nonneg _)
  by_contra hh
  push Not at hh
  exact absurd (Real.cos_le_cos_of_nonneg_of_le_pi h0 (InnerProductGeometry.angle_le_pi _ _) hh) (not_le.2 hc)

theorem disjoint_cones {u v : E3} {ρ σ : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hρ : 0 ≤ ρ)
    (hσ : 0 ≤ σ) (h : ρ + σ ≤ Real.arccos (inner ℝ u v)) :
    Disjoint (cone u (Real.cos ρ)) (cone v (Real.cos σ)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have a := angle_lt_of_mem hu hρ hx
  have b := angle_lt_of_mem hv hσ hx'
  have t := InnerProductGeometry.angle_le_angle_add_angle u x v
  rw [InnerProductGeometry.angle_comm x v] at t
  rw [InnerProductGeometry.angle, hu, hv, mul_one, div_one] at t
  linarith

theorem norm_toLp_eq_one {u : Fin 3 → ℝ} (h : u ⬝ᵥ u = 1) : ‖(WithLp.toLp 2 u : E3)‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 u : E3)), norm_toLp_sq]
  rw [dot3] at h
  rw [show u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 by linarith, Real.sqrt_one]

theorem inner_toLp (u v : Fin 3 → ℝ) : inner ℝ (WithLp.toLp 2 u : E3) (WithLp.toLp 2 v) = u ⬝ᵥ v := by
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

/-- The packing inequality, given the volume bound for each cone. -/
theorem packing_of_volume {ι : Type*} (s : Finset ι) (u : ι → Fin 3 → ℝ) (ρ : ι → ℝ)
    (hu : ∀ i ∈ s, u i ⬝ᵥ u i = 1) (hρ : ∀ i ∈ s, 0 ≤ ρ i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ i + ρ j ≤ Real.arccos (u i ⬝ᵥ u j))
    (hv : ∀ i ∈ s, ENNReal.ofReal (2 * Real.pi / 3 * (1 - Real.cos (ρ i))) ≤
      volume (cone (WithLp.toLp 2 (u i)) (Real.cos (ρ i)))) :
    ∑ i ∈ s, (1 - Real.cos (ρ i)) ≤ 2 := by
  have hpi := Real.pi_pos
  have hd : (s : Set ι).PairwiseDisjoint fun i => cone (WithLp.toLp 2 (u i)) (Real.cos (ρ i)) := by
    intro i hi j hj hij
    exact disjoint_cones (norm_toLp_eq_one (hu i hi)) (norm_toLp_eq_one (hu j hj)) (hρ i hi) (hρ j hj)
      (by rw [inner_toLp]; exact hsep i hi j hj hij)
  have hsub : (⋃ i ∈ s, cone (WithLp.toLp 2 (u i)) (Real.cos (ρ i))) ⊆ Metric.ball (0 : E3) 1 := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨i, -, hx⟩ := hx
    exact mem_ball_zero_iff.2 hx.1
  have h := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hd fun i _ => (isOpen_cone _ _).measurableSet, EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one, one_pow, one_mul] at h
  have h' := (Finset.sum_le_sum hv).trans h
  have hnn : ∀ i ∈ s, 0 ≤ 2 * Real.pi / 3 * (1 - Real.cos (ρ i)) := fun i _ =>
    mul_nonneg (by positivity) (by linarith [Real.cos_le_one (ρ i)])
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.ofReal_le_ofReal_iff (by positivity), ← Finset.mul_sum] at h'
  have h3 : 2 * Real.pi / 3 * ∑ i ∈ s, (1 - Real.cos (ρ i)) ≤ 2 * Real.pi / 3 * 2 := by linarith
  exact le_of_mul_le_mul_left h3 (by positivity)

theorem cap_packing_pf {ι : Type*} (s : Finset ι) (u : ι → Fin 3 → ℝ) (ρ : ι → ℝ)
    (hu : ∀ i ∈ s, u i ⬝ᵥ u i = 1) (hρ : ∀ i ∈ s, 0 ≤ ρ i ∧ ρ i ≤ Real.pi / 2)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ i + ρ j ≤ Real.arccos (u i ⬝ᵥ u j)) :
    ∑ i ∈ s, (1 - Real.cos (ρ i)) ≤ 2 := by
  have hpi := Real.pi_pos
  refine packing_of_volume s u ρ hu (fun i hi => (hρ i hi).1) hsep fun i hi => ?_
  exact volume_cone_ge _ (norm_toLp_eq_one (hu i hi))
    (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(hρ i hi).1]) (hρ i hi).2) (Real.cos_le_one _)

end TwoRowOrder.Work
