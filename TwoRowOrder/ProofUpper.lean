import TwoRowOrder.ProofAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The upper bound, from the cap-packing inequality taken as a hypothesis (`CapPacking`). -/
namespace TwoRowOrder.Work
open Matrix

/-- The statement of `cap_packing` for index types in `Type`. -/
def CapPacking : Prop := ∀ {ι : Type} (s : Finset ι) (u : ι → Fin 3 → ℝ) (ρ : ι → ℝ),
    (∀ i ∈ s, u i ⬝ᵥ u i = 1) → (∀ i ∈ s, 0 ≤ ρ i ∧ ρ i ≤ Real.pi / 2) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ i + ρ j ≤ Real.arccos (u i ⬝ᵥ u j)) →
    ∑ i ∈ s, (1 - Real.cos (ρ i)) ≤ 2

/-- The graph of `sin` on `[0, π]` lies below its tangent lines. -/
theorem sin_le_tangent {a x : ℝ} (ha : a ∈ Set.Icc 0 Real.pi) (hx : x ∈ Set.Icc 0 Real.pi) :
    Real.sin x ≤ Real.sin a + Real.cos a * (x - a) := by
  rcases lt_trichotomy x a with h | h | h
  · obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos h Real.continuous_sin.continuousOn
      fun y _ => Real.hasDerivAt_sin y
    have hca : Real.cos a ≤ Real.cos c :=
      Real.cos_le_cos_of_nonneg_of_le_pi (hx.1.trans hc.1.le) ha.2 hc.2.le
    rw [eq_div_iff (by linarith)] at e
    nlinarith
  · subst h; simp
  · obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos h Real.continuous_sin.continuousOn
      fun y _ => Real.hasDerivAt_sin y
    have hca : Real.cos c ≤ Real.cos a :=
      Real.cos_le_cos_of_nonneg_of_le_pi ha.1 (hc.2.le.trans hx.2) hc.1.le
    rw [eq_div_iff (by linarith)] at e
    nlinarith

/-- Hint 8, for `0 ≤ x`. -/
theorem one_sub_cos_ge {a x : ℝ} (ha : a ∈ Set.Icc 0 (Real.pi / 2)) (hx : x ∈ Set.Icc 0 (Real.pi / 2)) :
    (1 - Real.cos a) + Real.sin a * (x - a) ≤ 1 - Real.cos x := by
  have := sin_le_tangent (a := Real.pi / 2 - a) (x := Real.pi / 2 - x) ⟨by linarith [ha.2], by linarith [ha.1, Real.pi_pos]⟩
    ⟨by linarith [hx.2], by linarith [hx.1, Real.pi_pos]⟩
  rw [Real.sin_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub] at this
  linarith

/-- The tangent line of hint 7: if `sin θ ≥ sin a / x` then `θ ≥ a + tan a * (1 - x)`. -/
theorem angle_ge {a θ x : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2)
    (h : Real.sin a ≤ x * Real.sin θ) : a + Real.sin a / Real.cos a * (1 - x) ≤ θ := by
  have hpi := Real.pi_pos
  have sa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have ca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
  have sθ : 0 < Real.sin θ := by
    rcases hθ0.eq_or_lt with h0 | h0
    · rw [← h0, Real.sin_zero, mul_zero] at h; linarith
    · exact Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have t := sin_le_tangent (a := a) (x := θ) ⟨ha0.le, by linarith⟩ ⟨hθ0, by linarith⟩
  have key : Real.sin a * (Real.sin θ - Real.sin a) ≤ Real.sin θ * (Real.cos a * (θ - a)) := by
    rcases le_total a θ with hle | hle
    · have : Real.sin a ≤ Real.sin θ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ hle
      have p : 0 ≤ Real.cos a * (θ - a) := mul_nonneg ca.le (by linarith)
      nlinarith
    · have : Real.sin θ ≤ Real.sin a := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) ha.le hle
      have p : Real.cos a * (θ - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ca.le (by linarith)
      nlinarith
  have k2 : Real.sin a * (1 - x) ≤ Real.cos a * (θ - a) := by
    have : Real.sin θ * (Real.sin a * (1 - x)) ≤ Real.sin θ * (Real.cos a * (θ - a)) := by nlinarith
    exact le_of_mul_le_mul_left this sθ
  have k3 : Real.sin a / Real.cos a * (1 - x) ≤ θ - a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ca]; linarith
  linarith

/-- A pair of columns: with `u, v` the normalized Bloch vectors, half the angle has sine at least `2 √t / (e + f)`. -/
theorem half_angle {e f t d : ℝ} (he : 0 < e) (hf : 0 < f) (ht : 0 < t) (hd1 : -1 ≤ d)
    (h : t ≤ (e * f - e * f * d) / 2) :
    2 * √t ≤ (e + f) * Real.sin (Real.arccos d / 2) := by
  have hef : 0 < e * f := mul_pos he hf
  have hd2 : d ≤ 1 := by
    by_contra hh; push Not at hh; nlinarith
  have hs0 : 0 ≤ Real.sin (Real.arccos d / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.arccos_nonneg d]) (by linarith [Real.arccos_le_pi d, Real.pi_pos])
  have hs : Real.sin (Real.arccos d / 2) ^ 2 = (1 - d) / 2 := by
    have := Real.cos_sq (Real.arccos d / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.cos_arccos hd1 hd2] at this
    have := Real.sin_sq_add_cos_sq (Real.arccos d / 2)
    linarith
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, mul_pow, Real.sq_sqrt ht.le, hs]
  nlinarith [sq_nonneg (e - f), mul_nonneg (sq_nonneg (e - f)) (by linarith : 0 ≤ 1 - d)]

theorem dot_ge_neg_one (u v : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) : -1 ≤ u ⬝ᵥ v := by
  rw [dot3] at *
  nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1), sq_nonneg (u 2 + v 2)]

theorem least_le_of_cap (cap : CapPacking) {n : ℕ} (F : Matrix (Fin 2) (Fin n) ℂ) (hF : F ∈ parseval ℂ 2 n) :
    least F ≤ 16 * ((n : ℝ) - 1) / (n : ℝ) ^ 4 := by
  rcases lt_or_ge n 3 with hn | hn
  · have h := least_le_average_pf F hF
    obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    · rw [least_of_lt (by norm_num)]; simp
    · rw [least_of_lt (by norm_num)]; simp
    · refine h.trans (by norm_num)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set t := least F with ht
  rcases le_or_gt t 0 with h0 | h0
  · exact h0.trans (div_nonneg (by linarith) (by positivity))
  obtain ⟨sE, sB⟩ := (mem_parseval_iff_pf F).1 hF
  set e : Fin n → ℝ := fun i => energy (column F i) with he
  have hge : ∀ i, ((n : ℝ) - 1) * t ≤ e i := energy_ge F hF
  have hepos : ∀ i, 0 < e i := fun i => lt_of_lt_of_le (mul_pos (by linarith) h0) (hge i)
  have hav := least_le_average_pf F hF
  rw [← ht, le_div_iff₀ (by nlinarith)] at hav
  have hst : 0 < √t := Real.sqrt_pos.2 h0
  have hst2 : √t ^ 2 = t := Real.sq_sqrt h0.le
  set c := (n : ℝ) * √t / 2 with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c ^ 2 = (n : ℝ) ^ 2 * t / 4 := by rw [hc, div_pow, mul_pow, hst2]; norm_num
  have hc1 : c < 1 := by
    have : c ^ 2 < 1 := by
      rw [hc2]
      nlinarith [mul_pos hn0 h0, mul_nonneg (mul_pos hn0 h0).le (by linarith : (0 : ℝ) ≤ n - 3)]
    nlinarith
  set A := Real.arcsin c with hA
  have sA : Real.sin A = c := Real.sin_arcsin (by linarith) hc1.le
  have hA0 : 0 < A := Real.arcsin_pos.2 hc0
  have hA1 : A < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hc1
  have hAm : A ∈ Set.Icc 0 (Real.pi / 2) := ⟨hA0.le, hA1.le⟩
  have cA : 0 < Real.cos A := Real.cos_pos_of_mem_Ioo ⟨by linarith, hA1⟩
  have sc := Real.sin_sq_add_cos_sq A
  set l := Real.sin A / Real.cos A with hl
  have hl0 : 0 < l := div_pos (by rw [sA]; exact hc0) cA
  set b : Fin n → ℝ := fun i => (n : ℝ) * e i / 2 with hb
  have sb : ∑ i, b i = n := by
    have : ∀ i, b i = (n : ℝ) / 2 * e i := fun i => by rw [hb]; ring
    simp_rw [this]
    rw [← Finset.mul_sum, sE]; ring
  set R : Fin n → ℝ := fun i => A + l * (1 - b i) with hR
  let u : Fin n → Fin 3 → ℝ := fun i => (1 / e i) • bloch (column F i)
  have hu : ∀ i, u i ⬝ᵥ u i = 1 := by
    intro i
    have := hepos i
    change ((1 / e i) • bloch (column F i)) ⬝ᵥ ((1 / e i) • bloch (column F i)) = 1
    rw [smul_dotProduct, dotProduct_smul, bloch_dot_self_pf, smul_eq_mul, smul_eq_mul]
    change 1 / e i * (1 / e i * e i ^ 2) = 1
    field_simp
  have hsep : ∀ i j, i ≠ j → R i + R j ≤ Real.arccos (u i ⬝ᵥ u j) := by
    intro i j hij
    have hi := hepos i
    have hj := hepos j
    have hz : bloch (column F i) ⬝ᵥ bloch (column F j) = e i * e j * (u i ⬝ᵥ u j) := by
      change _ = e i * e j * (((1 / e i) • bloch (column F i)) ⬝ᵥ ((1 / e j) • bloch (column F j)))
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      field_simp
    have hp : t ≤ (e i * e j - e i * e j * (u i ⬝ᵥ u j)) / 2 := by
      rw [← hz]
      refine (least_le_pair F hij).trans (le_of_eq ?_)
      exact pair_eq (column F i) (column F j)
    have h1 := half_angle hi hj h0 (dot_ge_neg_one _ _ (hu i) (hu j)) hp
    have h2 := angle_ge (θ := Real.arccos (u i ⬝ᵥ u j) / 2) (x := (b i + b j) / 2) hA0 hA1
      (by linarith [Real.arccos_nonneg (u i ⬝ᵥ u j)]) (by linarith [Real.arccos_le_pi (u i ⬝ᵥ u j)])
      (by
        rw [sA]
        have : (b i + b j) / 2 * Real.sin (Real.arccos (u i ⬝ᵥ u j) / 2)
          = n / 4 * ((e i + e j) * Real.sin (Real.arccos (u i ⬝ᵥ u j) / 2)) := by rw [hb]; ring
        rw [this, hc]
        nlinarith)
    have : R i + R j = 2 * (A + l * (1 - (b i + b j) / 2)) := by rw [hR]; ring
    rw [this]
    linarith
  have hRle : ∀ i, R i ≤ Real.pi / 2 := by
    intro i
    have hbi : c ^ 2 ≤ b i := by
      have := hge i
      rw [hc2]
      change _ ≤ (n : ℝ) * e i / 2
      have h3 : (n : ℝ) * (((n : ℝ) - 1) * t) ≤ n * e i := mul_le_mul_of_nonneg_left this hn0.le
      nlinarith [mul_pos hn0 h0, mul_nonneg (mul_pos hn0 h0).le (by linarith : (0 : ℝ) ≤ n - 3)]
    have h1 : l * (1 - b i) ≤ Real.sin A * Real.cos A := by
      have : l * (1 - c ^ 2) = Real.sin A * Real.cos A := by
        rw [hl, ← sA, show 1 - Real.sin A ^ 2 = Real.cos A ^ 2 by linarith]; field_simp
      rw [← this]
      exact mul_le_mul_of_nonneg_left (by linarith) hl0.le
    have h2 : Real.cos A ≤ Real.pi / 2 - A := by
      rw [← Real.sin_pi_div_two_sub]; exact Real.sin_le (by linarith)
    have h3 : Real.sin A * Real.cos A ≤ Real.cos A := by nlinarith [Real.sin_le_one A]
    change A + l * (1 - b i) ≤ _
    linarith
  have hcap := cap (Finset.univ.filter fun i => 0 < R i) u R (fun i _ => hu i)
    (fun i hi => ⟨(Finset.mem_filter.1 hi).2.le, hRle i⟩) (fun i _ j _ hij => hsep i j hij)
  have hterm : ∀ i, (1 - Real.cos A) + Real.sin A * (R i - A) ≤ if 0 < R i then 1 - Real.cos (R i) else 0 := by
    intro i
    split_ifs with h
    · exact one_sub_cos_ge hAm ⟨h.le, hRle i⟩
    · have := one_sub_cos_ge hAm (x := 0) ⟨le_rfl, by linarith⟩
      rw [Real.cos_zero] at this
      push Not at h
      have h' : Real.sin A * R i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by rw [sA]; exact hc0.le) h
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [← Finset.sum_filter] at hsum
  have hs1 : ∑ i, ((1 - Real.cos A) + Real.sin A * (R i - A)) = n * (1 - Real.cos A) := by
    have : ∀ i, (1 - Real.cos A) + Real.sin A * (R i - A) = (1 - Real.cos A) + Real.sin A * l - Real.sin A * l * b i := by
      intro i; rw [hR]; ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sb]
    simp; ring
  rw [hs1] at hsum
  have hfin : (n : ℝ) * (1 - Real.cos A) ≤ 2 := hsum.trans hcap
  have hq : c ^ 2 * (n : ℝ) ^ 2 ≤ 4 * (n - 1) := by
    have h1 : (n : ℝ) - 2 ≤ n * Real.cos A := by linarith
    have h2 : ((n : ℝ) - 2) ^ 2 ≤ (n * Real.cos A) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    have h3 : c ^ 2 = 1 - Real.cos A ^ 2 := by rw [← sA]; linarith
    rw [h3]
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  rw [hc2] at hq
  nlinarith

end TwoRowOrder.Work
