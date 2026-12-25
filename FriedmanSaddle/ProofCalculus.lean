import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Calculus on a line, for any finite family of cubics `cub p l q t k s = p k + s l k + s² q k + s³ t k`: the first and
second derivatives of `∑ u_k log (cub_k²) - U log (∑ cub_k²)`, and the strict second derivative test.
-/
namespace FriedmanSaddle.Work
open Filter Topology

variable {ι : Type*} [Fintype ι]

/-- The cubic of index `k` at `s`. -/
def cub (p l q t : ι → ℝ) (k : ι) (s : ℝ) : ℝ := p k + s * l k + s ^ 2 * q k + s ^ 3 * t k

/-- Its derivative. -/
def cub1 (l q t : ι → ℝ) (k : ι) (s : ℝ) : ℝ := l k + 2 * s * q k + 3 * s ^ 2 * t k

/-- The function on the line. -/
noncomputable def lineLog (u p l q t : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ k, u k * Real.log (cub p l q t k s ^ 2) - (∑ k, u k) * Real.log (∑ k, cub p l q t k s ^ 2)

/-- Its derivative where no cubic vanishes. -/
noncomputable def lineLog1 (u p l q t : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ k, u k * (2 * cub1 l q t k s / cub p l q t k s) -
    (∑ k, u k) * ((∑ k, 2 * cub p l q t k s * cub1 l q t k s) / ∑ k, cub p l q t k s ^ 2)

omit [Fintype ι] in
theorem hasDerivAt_cub (p l q t : ι → ℝ) (k : ι) (s : ℝ) : HasDerivAt (cub p l q t k) (cub1 l q t k s) s := by
  have h1 := ((hasDerivAt_id s).mul_const (l k)).const_add (p k)
  have h2 := (hasDerivAt_pow 2 s).mul_const (q k)
  have h3 := (hasDerivAt_pow 3 s).mul_const (t k)
  refine ((h1.add h2).add h3).congr_deriv ?_
  simp only [cub1]
  push_cast
  ring

omit [Fintype ι] in
theorem hasDerivAt_cub1 (l q t : ι → ℝ) (k : ι) (s : ℝ) :
    HasDerivAt (cub1 l q t k) (2 * q k + 6 * s * t k) s := by
  have h2 := (((hasDerivAt_id s).const_mul 2).mul_const (q k)).const_add (l k)
  have h3 := ((hasDerivAt_pow 2 s).const_mul 3).mul_const (t k)
  refine (h2.add h3).congr_deriv ?_
  push_cast
  ring

theorem sumSq_pos [Nonempty ι] (f : ι → ℝ) (h : ∀ k, f k ≠ 0) : 0 < ∑ k, f k ^ 2 :=
  Finset.sum_pos (fun k _ => by have := h k; positivity) Finset.univ_nonempty

theorem hasDerivAt_lineLog [Nonempty ι] (u p l q t : ι → ℝ) (s : ℝ) (h : ∀ k, cub p l q t k s ≠ 0) :
    HasDerivAt (lineLog u p l q t) (lineLog1 u p l q t s) s := by
  have hQ := (sumSq_pos (fun k => cub p l q t k s) h).ne'
  have a : HasDerivAt (fun s => ∑ k, u k * Real.log (cub p l q t k s ^ 2))
      (∑ k, u k * (2 * cub1 l q t k s / cub p l q t k s)) s := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    refine ((((hasDerivAt_cub p l q t k s).fun_pow 2).log (pow_ne_zero 2 (h k))).const_mul (u k)).congr_deriv ?_
    have := h k
    push_cast
    field_simp
  have b : HasDerivAt (fun s => ∑ k, cub p l q t k s ^ 2) (∑ k, 2 * cub p l q t k s * cub1 l q t k s) s := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    refine ((hasDerivAt_cub p l q t k s).fun_pow 2).congr_deriv ?_
    push_cast
    ring
  exact a.sub ((b.log hQ).const_mul (∑ k, u k))

theorem eventually_ne (p l q t : ι → ℝ) (h : ∀ k, p k ≠ 0) : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k, cub p l q t k s ≠ 0 := by
  refine Filter.eventually_all.2 fun k => ?_
  refine (hasDerivAt_cub p l q t k 0).continuousAt.eventually_ne ?_
  simpa [cub] using h k

theorem hasDerivAt_lineLog_zero [Nonempty ι] (u p l q t : ι → ℝ) (h : ∀ k, p k ≠ 0) :
    HasDerivAt (lineLog u p l q t)
      (∑ k, u k * (2 * l k / p k) - (∑ k, u k) * ((∑ k, 2 * p k * l k) / ∑ k, p k ^ 2)) 0 := by
  have := hasDerivAt_lineLog u p l q t 0 (by simpa [cub] using h)
  simpa [lineLog1, cub, cub1] using this

theorem hasDerivAt_deriv_lineLog [Nonempty ι] (u p l q t : ι → ℝ) (h : ∀ k, p k ≠ 0) :
    HasDerivAt (deriv (lineLog u p l q t))
      (∑ k, u k * (2 * (2 * q k * p k - l k ^ 2) / p k ^ 2) -
        (∑ k, u k) * (((∑ k, 2 * (l k ^ 2 + 2 * p k * q k)) * (∑ k, p k ^ 2) - (∑ k, 2 * p k * l k) ^ 2) /
          (∑ k, p k ^ 2) ^ 2)) 0 := by
  have h0 : ∀ k, cub p l q t k 0 = p k := fun k => by simp [cub]
  have h1 : ∀ k, cub1 l q t k 0 = l k := fun k => by simp [cub1]
  have hQ := (sumSq_pos p h).ne'
  have e : deriv (lineLog u p l q t) =ᶠ[𝓝 0] lineLog1 u p l q t :=
    (eventually_ne p l q t h).mono fun s hs => (hasDerivAt_lineLog u p l q t s hs).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  have a : HasDerivAt (fun s => ∑ k, u k * (2 * cub1 l q t k s / cub p l q t k s))
      (∑ k, u k * (2 * (2 * q k * p k - l k ^ 2) / p k ^ 2)) 0 := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    refine ((((hasDerivAt_cub1 l q t k 0).const_mul 2).fun_div (hasDerivAt_cub p l q t k 0)
      (by rw [h0]; exact h k)).const_mul (u k)).congr_deriv ?_
    rw [h0, h1]
    ring
  have b : HasDerivAt (fun s => ∑ k, cub p l q t k s ^ 2) (∑ k, 2 * p k * l k) 0 := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    refine ((hasDerivAt_cub p l q t k 0).fun_pow 2).congr_deriv ?_
    rw [h0, h1]
    push_cast
    ring
  have c : HasDerivAt (fun s => ∑ k, 2 * cub p l q t k s * cub1 l q t k s)
      (∑ k, 2 * (l k ^ 2 + 2 * p k * q k)) 0 := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    refine (((hasDerivAt_cub p l q t k 0).const_mul 2).fun_mul (hasDerivAt_cub1 l q t k 0)).congr_deriv ?_
    rw [h0, h1]
    ring
  refine (a.sub ((c.fun_div b (by simpa only [h0] using hQ)).const_mul (∑ k, u k))).congr_deriv ?_
  simp only [h0, h1]
  ring

/-- Strict second derivative test, minimum. -/
theorem strict_min {f : ℝ → ℝ} {D : ℝ} (h0 : HasDerivAt f 0 0) (h : HasDerivAt (deriv f) D 0) (hD : 0 < D) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), f 0 < f s := by
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := deriv f) (x₀ := 0) (by rw [h.deriv]; exact hD) h0.deriv
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 hs
  have Hp : ∀ x, 0 < x → x < ε → 0 < deriv f x := fun x hx hxε => by
    have := H (y := x) (by rw [Real.dist_eq, sub_zero, abs_of_pos hx]; exact hxε)
    rw [sub_zero, sign_pos hx] at this
    exact sign_eq_one_iff.1 this
  have Hn : ∀ x, x < 0 → -ε < x → deriv f x < 0 := fun x hx hxε => by
    have := H (y := x) (by rw [Real.dist_eq, sub_zero, abs_of_neg hx]; linarith)
    rw [sub_zero, sign_neg hx] at this
    exact sign_eq_neg_one_iff.1 this
  have hc : ∀ x, -ε < x → x < ε → ContinuousAt f x := fun x h1 h2 => by
    rcases lt_trichotomy x 0 with hx | hx | hx
    · exact (differentiableAt_of_deriv_ne_zero (Hn x hx h1).ne).continuousAt
    · rw [hx]; exact h0.continuousAt
    · exact (differentiableAt_of_deriv_ne_zero (Hp x hx h2).ne').continuousAt
  rw [eventually_nhdsWithin_iff]
  refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun s hs' hne => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_lt] at hs'
  rcases lt_or_gt_of_ne (show s ≠ 0 from hne) with hx | hx
  · refine strictAntiOn_of_deriv_neg (convex_Icc s 0) (fun x hx' => (hc x ?_ ?_).continuousWithinAt) (fun x hx' => ?_)
      (Set.left_mem_Icc.2 hx.le) (Set.right_mem_Icc.2 hx.le) hx
    · linarith [hx'.1, hs'.1]
    · linarith [hx'.2]
    · rw [interior_Icc] at hx'
      exact Hn x hx'.2 (by linarith [hx'.1, hs'.1])
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 s) (fun x hx' => (hc x ?_ ?_).continuousWithinAt) (fun x hx' => ?_)
      (Set.left_mem_Icc.2 hx.le) (Set.right_mem_Icc.2 hx.le) hx
    · linarith [hx'.1]
    · linarith [hx'.2, hs'.2]
    · rw [interior_Icc] at hx'
      exact Hp x hx'.1 (by linarith [hx'.2, hs'.2])

/-- Strict second derivative test, maximum. -/
theorem strict_max {f : ℝ → ℝ} {D : ℝ} (h0 : HasDerivAt f 0 0) (h : HasDerivAt (deriv f) D 0) (hD : D < 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), f s < f 0 := by
  have a : HasDerivAt (fun s => -f s) 0 0 := by simpa using h0.fun_neg
  have b : HasDerivAt (deriv fun s => -f s) (-D) 0 := by
    have : (deriv fun s => -f s) = fun s => -deriv f s := by
      funext s
      exact deriv.fun_neg
    rw [this]
    exact h.fun_neg
  filter_upwards [strict_min a b (neg_pos.2 hD)] with s hs
  exact neg_lt_neg_iff.1 hs

end FriedmanSaddle.Work
