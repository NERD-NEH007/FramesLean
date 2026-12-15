/-
Real-variable estimates for Section 4: the convexity bound for `arcsin`, the half-angle form of
`arccos`, and the chord estimate used for a new site against a retained site.
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

namespace Symmetry2n

open Real

/-- Convexity of `arcsin` on `[0,1]`: `arcsin t ≤ (t/U) arcsin U` for `0 ≤ t ≤ U ≤ 1`. -/
lemma arcsin_le_div_mul {t U : ℝ} (ht : 0 ≤ t) (htU : t ≤ U) (hU : U ≤ 1) (hU0 : 0 < U) :
    arcsin t ≤ t / U * arcsin U := by
  set φ := arcsin U with hφ
  set l := t / U with hl
  have hl0 : 0 ≤ l := div_nonneg ht hU0.le
  have hl1 : l ≤ 1 := (div_le_one hU0).2 htU
  have hφ0 : 0 ≤ φ := arcsin_nonneg.2 hU0.le
  have hφ1 : φ ≤ π / 2 := arcsin_le_pi_div_two U
  have hsin : sin φ = U := sin_arcsin (by linarith) hU
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2 (x := φ) (y := 0)
    ⟨hφ0, by linarith [pi_pos]⟩ ⟨le_rfl, pi_pos.le⟩ hl0 (sub_nonneg.2 hl1) (by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, add_zero] at hconc
  rw [hsin] at hconc
  have hlt : l * U = t := by rw [hl]; field_simp
  rw [hlt] at hconc
  calc arcsin t ≤ arcsin (sin (l * φ)) := arcsin_le_arcsin hconc
    _ = l * φ := arcsin_sin (by nlinarith [pi_pos]) (by nlinarith [pi_pos])

/-- Two-term form: if `t₁ + 2 t₂ ≤ c U` with `t₁, t₂ ≤ U ≤ 1`, then
`arcsin t₁ + 2 arcsin t₂ ≤ c arcsin U`. -/
lemma arcsin_sum_le {t₁ t₂ U c : ℝ} (h1 : 0 ≤ t₁) (h2 : 0 ≤ t₂) (h1U : t₁ ≤ U) (h2U : t₂ ≤ U)
    (hU : U ≤ 1) (hU0 : 0 < U) (hsum : t₁ + 2 * t₂ ≤ c * U) :
    arcsin t₁ + 2 * arcsin t₂ ≤ c * arcsin U := by
  have a1 := arcsin_le_div_mul h1 h1U hU hU0
  have a2 := arcsin_le_div_mul h2 h2U hU hU0
  have hφ0 : 0 ≤ arcsin U := arcsin_nonneg.2 hU0.le
  have : t₁ / U + 2 * (t₂ / U) ≤ c := by
    have e : t₁ / U + 2 * (t₂ / U) = (t₁ + 2 * t₂) / U := by field_simp
    rw [e, div_le_iff₀ hU0]
    linarith
  calc arcsin t₁ + 2 * arcsin t₂ ≤ t₁ / U * arcsin U + 2 * (t₂ / U * arcsin U) := by linarith
    _ = (t₁ / U + 2 * (t₂ / U)) * arcsin U := by ring
    _ ≤ c * arcsin U := mul_le_mul_of_nonneg_right this hφ0

/-- Half-angle form: `arccos z = 2 arcsin √((1 - z)/2)` for `z ∈ [-1, 1]`. -/
lemma arccos_eq_two_arcsin {z : ℝ} (h1 : -1 ≤ z) (h2 : z ≤ 1) :
    arccos z = 2 * arcsin √((1 - z) / 2) := by
  have h0 := arccos_nonneg z
  have hpi := arccos_le_pi z
  have hs : sin (arccos z / 2) = √((1 - z) / 2) := by
    rw [sin_half_eq_sqrt h0 (by linarith [pi_pos]), cos_arccos h1 h2]
  rw [← hs, arcsin_sin (by linarith [pi_pos]) (by linarith)]
  ring

/-- `arcsin √(1 - z²) ≤ arccos z`. -/
lemma arcsin_sqrt_le_arccos {z : ℝ} (h1 : -1 ≤ z) (h2 : z ≤ 1) :
    arcsin √(1 - z ^ 2) ≤ arccos z := by
  rcases le_or_gt 0 z with hz | hz
  · rw [arccos_eq_arcsin hz]
  · have : π / 2 < arccos z := by
      have : arcsin z < 0 := arcsin_lt_zero.2 hz
      rw [arccos_eq_pi_div_two_sub_arcsin]
      linarith
    linarith [arcsin_le_pi_div_two √(1 - z ^ 2)]

/-- **Chord estimate.** A new site at polar angle `arcsin σ` (unit vector
`(σc, σs, √(1-σ²))`, `c² + s² = 1`) against a unit vector `(x, y, z)` whose polar angle
`arccos z` exceeds `arcsin σ + 2 arcsin t` satisfies `1 - q·u ≥ 2 t²`. -/
lemma chord_bound {σ c s x y z t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hcs : c ^ 2 + s ^ 2 = 1)
    (hu : x ^ 2 + y ^ 2 + z ^ 2 = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hang : arcsin σ + 2 * arcsin t ≤ arccos z) :
    2 * t ^ 2 ≤ 1 - (σ * c * x + σ * s * y + √(1 - σ ^ 2) * z) := by
  have hz1 : -1 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hz2 : z ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
  set φ := arccos z - arcsin σ with hφ
  have hα0 : 0 ≤ arcsin σ := arcsin_nonneg.2 hσ0
  have hψ0 : 0 ≤ arcsin t := arcsin_nonneg.2 ht0
  have hφπ : φ ≤ π := by linarith [arccos_le_pi z]
  have hcos : cos φ ≤ cos (2 * arcsin t) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) hφπ (by linarith)
  have hc2 : cos (2 * arcsin t) = 1 - 2 * t ^ 2 := by
    rw [cos_two_mul, cos_arcsin]
    rw [Real.sq_sqrt (by nlinarith)]; ring
  have hcφ : cos φ = z * √(1 - σ ^ 2) + √(1 - z ^ 2) * σ := by
    rw [hφ, cos_sub, cos_arccos hz1 hz2, cos_arcsin, sin_arccos, sin_arcsin (by linarith) hσ1]
  -- Cauchy–Schwarz in the first two coordinates
  have hxy : c * x + s * y ≤ √(1 - z ^ 2) := by
    have h1 : 1 - z ^ 2 = x ^ 2 + y ^ 2 := by linarith
    rw [h1]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (c * y - s * x)]
  have : σ * c * x + σ * s * y ≤ σ * √(1 - z ^ 2) := by
    have := mul_le_mul_of_nonneg_left hxy hσ0
    linarith [this]
  linarith

end Symmetry2n
