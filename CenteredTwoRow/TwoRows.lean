import CenteredTwoRow.Statement
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
Real frames with two rows: the upper bound `ν n` for the least squared minor and its equality case.

The tangent inequalities, the polar form and the cyclic estimate (`sin_lt_tangent` to `sin_tie`) are taken from
`TieCount/Proof.lean`, section `TwoRows`, with the constant written as `nu`. New here: `upper_bound` and `equality_case`.
Of the pinned file only the definitions and the `Fintype` instance are used, never the placeholder theorems.
-/
namespace CenteredTwoRow.Pf
open Matrix Real

theorem least_le_minor {n : ℕ} (F : Matrix (Fin 2) (Fin n) ℝ) (c : Fin 2 ↪o Fin n) : least F ≤ minor F c :=
  ciInf_le (Set.finite_range _).bddBelow c

/-! ### Tangent inequalities -/

/-- `sin` lies strictly below its tangents on `(0, π)`. -/
theorem sin_lt_tangent {x y : ℝ} (hx0 : 0 < x) (hx : x < π) (hy0 : 0 < y) (hy : y < π) (hxy : y ≠ x) :
    sin y < sin x + cos x * (y - x) := by
  have hx' : x ∈ Set.Icc 0 π := ⟨hx0.le, hx.le⟩
  have hy' : y ∈ Set.Icc 0 π := ⟨hy0.le, hy.le⟩
  rcases lt_or_gt_of_ne hxy with h | h
  · have := strictConcaveOn_sin_Icc.lt_slope_of_hasDerivAt hy' hx' h (hasDerivAt_sin x)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · have := strictConcaveOn_sin_Icc.slope_lt_of_hasDerivAt hx' hy' h (hasDerivAt_sin x)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.2 h)] at this
    linarith

/-- `log sin` lies strictly below its tangents on `(0, π)`. -/
theorem log_sin_lt {x y : ℝ} (hx0 : 0 < x) (hx : x < π) (hy0 : 0 < y) (hy : y < π) (hxy : y ≠ x) :
    log (sin y) < log (sin x) + cos x / sin x * (y - x) := by
  have hsx := sin_pos_of_pos_of_lt_pi hx0 hx
  have hsy := sin_pos_of_pos_of_lt_pi hy0 hy
  have h1 := log_le_sub_one_of_pos (div_pos hsy hsx)
  rw [log_div hsy.ne' hsx.ne'] at h1
  have h2 : sin y / sin x - 1 < cos x / sin x * (y - x) := by
    rw [div_sub_one hsx.ne', div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right (by linarith [sin_lt_tangent hx0 hx hy0 hy hxy]) hsx
  linarith

theorem log_sin_le {x y : ℝ} (hx0 : 0 < x) (hx : x < π) (hy0 : 0 < y) (hy : y < π) :
    log (sin y) ≤ log (sin x) + cos x / sin x * (y - x) := by
  by_cases h : y = x
  · simp [h]
  · exact (log_sin_lt hx0 hx hy0 hy h).le

/-- `log` lies strictly below its tangents. -/
theorem log_lt_tangent {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (h : x ≠ a) : log x < log a + (x - a) / a := by
  have h1 : log (x / a) < x / a - 1 := log_lt_sub_one_of_pos (div_pos hx ha) fun e => h ((div_eq_one_iff_eq ha.ne').1 e)
  rw [log_div hx.ne' ha.ne', div_sub_one ha.ne'] at h1
  linarith

theorem log_le_tangent {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : log x ≤ log a + (x - a) / a := by
  by_cases h : x = a
  · simp [h]
  · exact (log_lt_tangent ha hx h).le

/-! ### The sines of the regular frame -/

theorem sin_mul_sub (n d : ℝ) (hn : 0 < n) :
    sin (π * d / n) - sin (π / n) = 2 * sin (π * (d - 1) / (2 * n)) * cos (π * (d + 1) / (2 * n)) := by
  rw [sin_sub_sin]
  congr 2
  · congr 1; field_simp
  · field_simp

theorem sin_ge {n d : ℝ} (hd : 1 ≤ d) (hdn : d + 1 ≤ n) : sin (π / n) ≤ sin (π * d / n) := by
  have hn : 0 < n := by linarith
  have h := sin_mul_sub n d hn
  have h1 : 0 ≤ sin (π * (d - 1) / (2 * n)) := by
    apply sin_nonneg_of_nonneg_of_le_pi
    · have := mul_nonneg pi_pos.le (sub_nonneg.2 hd); positivity
    · rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
  have h2 : 0 ≤ cos (π * (d + 1) / (2 * n)) := by
    apply cos_nonneg_of_neg_pi_div_two_le_of_le
    · have : 0 ≤ π * (d + 1) / (2 * n) := by have := pi_pos; positivity
      linarith [pi_pos]
    · rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
  have := mul_nonneg h1 h2
  linarith

theorem sin_gt {n d : ℝ} (hd : 1 < d) (hdn : d + 1 < n) : sin (π / n) < sin (π * d / n) := by
  have hn : 0 < n := by linarith
  have h := sin_mul_sub n d hn
  have h1 : 0 < sin (π * (d - 1) / (2 * n)) := by
    apply sin_pos_of_pos_of_lt_pi
    · have := mul_pos pi_pos (sub_pos.2 hd); positivity
    · rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have h2 : 0 < cos (π * (d + 1) / (2 * n)) := by
    apply cos_pos_of_mem_Ioo
    constructor
    · have : 0 ≤ π * (d + 1) / (2 * n) := by have := pi_pos; positivity
      linarith [pi_pos]
    · rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have := mul_pos h1 h2
  linarith

/-! ### Polar form of a real frame with two rows -/

theorem exists_polar (x y : ℝ) : ∃ ρ θ : ℝ, 0 ≤ θ ∧ θ < π ∧ x = ρ * cos θ ∧ y = ρ * sin θ := by
  set z : ℂ := ⟨x, y⟩ with hz
  have hx : x = ‖z‖ * cos z.arg := (Complex.norm_mul_cos_arg z).symm
  have hy : y = ‖z‖ * sin z.arg := (Complex.norm_mul_sin_arg z).symm
  rcases lt_or_ge z.arg 0 with h | h
  · refine ⟨-‖z‖, z.arg + π, by linarith [Complex.neg_pi_lt_arg z], by linarith, ?_, ?_⟩
    · rw [cos_add_pi]; linarith
    · rw [sin_add_pi]; linarith
  · rcases (Complex.arg_le_pi z).lt_or_eq with h' | h'
    · exact ⟨‖z‖, z.arg, h, h', hx, hy⟩
    · refine ⟨-‖z‖, 0, le_rfl, pi_pos, ?_, ?_⟩
      · rw [h', cos_pi] at hx; rw [cos_zero]; linarith
      · rw [h', sin_pi] at hy; rw [sin_zero]; linarith

variable {n : ℕ}

/-- `F` has columns `ρ_i (cos θ_i, sin θ_i)` with angles in `[0, π)`. -/
structure Polar (F : Matrix (Fin 2) (Fin n) ℝ) (ρ θ : Fin n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ θ i
  lt_pi : ∀ i, θ i < π
  fst : ∀ i, F 0 i = ρ i * cos (θ i)
  snd : ∀ i, F 1 i = ρ i * sin (θ i)

theorem exists_polar_frame (F : Matrix (Fin 2) (Fin n) ℝ) : ∃ ρ θ, Polar F ρ θ := by
  choose ρ θ h using fun i => exists_polar (F 0 i) (F 1 i)
  exact ⟨ρ, θ, fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2.1, fun i => (h i).2.2.2⟩

variable {F : Matrix (Fin 2) (Fin n) ℝ} {ρ θ : Fin n → ℝ}

theorem Polar.det (h : Polar F ρ θ) (c : Fin 2 ↪o Fin n) :
    (F.submatrix id c).det = ρ (c 0) * ρ (c 1) * sin (θ (c 1) - θ (c 0)) := by
  rw [Matrix.det_fin_two, sin_sub]
  simp only [Matrix.submatrix_apply, id_eq, h.fst, h.snd]
  ring

theorem Polar.minor (h : Polar F ρ θ) (c : Fin 2 ↪o Fin n) :
    minor F c = ρ (c 0) ^ 2 * ρ (c 1) ^ 2 * sin (θ (c 1) - θ (c 0)) ^ 2 := by
  rw [CenteredTwoRow.minor, h.det, Real.norm_eq_abs, sq_abs]
  ring

/-- The two-column set `{i, j}`. -/
theorem exists_pair {i j : Fin n} (hij : i < j) : ∃ c : Fin 2 ↪o Fin n, c 0 = i ∧ c 1 = j :=
  ⟨OrderEmbedding.ofStrictMono ![i, j] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simpa using hij), rfl, rfl⟩

theorem Polar.le_pair (h : Polar F ρ θ) {i j : Fin n} (hij : i ≠ j) :
    least F ≤ ρ i ^ 2 * ρ j ^ 2 * sin (θ j - θ i) ^ 2 := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · obtain ⟨c, h0, h1⟩ := exists_pair hlt
    have := least_le_minor F c
    rwa [h.minor, h0, h1] at this
  · obtain ⟨c, h0, h1⟩ := exists_pair hlt
    have := least_le_minor F c
    rw [h.minor, h0, h1, ← neg_sub, sin_neg, neg_sq] at this
    linarith

theorem Polar.rho_ne (h : Polar F ρ θ) (hn : 2 ≤ n) (hp : 0 < least F) (i : Fin n) : ρ i ≠ 0 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j, hj⟩ := exists_ne i
  intro h0
  have := hp.trans_le (h.le_pair hj.symm)
  simp [h0] at this

theorem Polar.injective (h : Polar F ρ θ) (hp : 0 < least F) : Function.Injective θ := by
  intro i j hij
  by_contra hne
  have := hp.trans_le (h.le_pair hne)
  simp [hij] at this

theorem Polar.sum_sq (h : Polar F ρ θ) (hF : F * Fᴴ = 1) : ∑ i, ρ i ^ 2 = 2 := by
  have := congrArg Matrix.trace hF
  rw [Matrix.trace_one, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib] at this
  simp only [Matrix.conjTranspose_apply, star_trivial, h.fst, h.snd, Fintype.card_fin] at this
  push_cast at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => by linear_combination (-(ρ i ^ 2)) * sin_sq_add_cos_sq (θ i)

theorem sin_step_pos (hn : 2 ≤ n) : 0 < sin (π / n) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply sin_pos_of_pos_of_lt_pi (div_pos pi_pos (by linarith))
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [pi_pos]

theorem log_nu (hn : 2 ≤ n) : log (nu n) = 2 * log (2 / n) + 2 * log (sin (π / n)) := by
  have hs := sin_step_pos hn
  have h0 : (0 : ℝ) < n := by have : 0 < n := by omega
                              exact_mod_cast this
  have : nu n = (2 / n) ^ 2 * sin (π / n) ^ 2 := by rw [nu]; ring
  rw [this, log_mul (by positivity) (by positivity), log_pow, log_pow]
  norm_num

theorem nu_pos (hn : 2 ≤ n) : 0 < nu n := by
  have hs := sin_step_pos hn
  have h0 : (0 : ℝ) < n := by have : 0 < n := by omega
                              exact_mod_cast this
  rw [nu]; positivity

/-- The cyclic gaps between consecutive angles, the last one through `π`. -/
noncomputable def step {N : ℕ} (T : Fin (N + 1) → ℝ) (k : Fin (N + 1)) : ℝ :=
  T (k + 1) - T k + if k = Fin.last N then π else 0

theorem cyclic {N : ℕ} (hN : 1 ≤ N) {L T : Fin (N + 1) → ℝ} {m : ℝ} (hL : ∀ k, 0 < L k) (hsum : ∑ k, L k = 2)
    (hT : StrictMono T) (h0 : ∀ k, 0 ≤ T k) (hπ : ∀ k, T k < π)
    (h : ∀ j k, j ≠ k → m ≤ L j * L k * sin (T k - T j) ^ 2) (hm : nu (N + 1) ≤ m) :
    m = nu (N + 1) ∧ (∀ k, L k = 2 / ((N + 1 : ℕ) : ℝ)) ∧ ∀ k, step T k = π / ((N + 1 : ℕ) : ℝ) := by
  set M : ℝ := ((N + 1 : ℕ) : ℝ) with hM
  have hM0 : 0 < M := by rw [hM]; positivity
  have hM2 : 2 ≤ M := by rw [hM]; exact_mod_cast (by omega : 2 ≤ N + 1)
  have hreg := nu_pos (n := N + 1) (by omega)
  have hmpos : 0 < m := hreg.trans_le hm
  have hstep : ∀ k, 0 < step T k ∧ step T k < π ∧ sin (step T k) ^ 2 = sin (T (k + 1) - T k) ^ 2 := by
    intro k
    by_cases hk : k = Fin.last N
    · subst hk
      have hlt : T 0 < T (Fin.last N) := hT (Fin.lt_def.2 (by rw [Fin.val_last, Fin.val_zero]; omega))
      rw [step, if_pos rfl, Fin.last_add_one]
      refine ⟨by linarith [h0 0, hπ (Fin.last N)], by linarith, ?_⟩
      rw [sin_add_pi, neg_sq]
    · have hlt : T k < T (k + 1) := hT (Fin.lt_add_one_iff.2 (Fin.lt_last_iff_ne_last.2 hk))
      rw [step, if_neg hk, add_zero]
      exact ⟨by linarith, by linarith [h0 k, hπ (k + 1)], rfl⟩
  have hne : ∀ k : Fin (N + 1), k ≠ k + 1 := by
    intro k hk
    have := (hstep k).1
    rw [step, ← hk, sub_self, zero_add] at this
    split_ifs at this with h1
    · have h2 := hT (show (0 : Fin (N + 1)) < Fin.last N from Fin.lt_def.2 (by rw [Fin.val_last, Fin.val_zero]; omega))
      rw [h1, Fin.last_add_one] at hk
      rw [hk] at h2
      exact lt_irrefl _ h2
    · exact lt_irrefl _ this
  have hshift : ∀ f : Fin (N + 1) → ℝ, ∑ k, f (k + 1) = ∑ k, f k := fun f =>
    Equiv.sum_comp (Equiv.addRight (1 : Fin (N + 1))) f
  have hgap : ∑ k, step T k = π := by
    simp only [step, Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift, sub_self, zero_add]
    simp
  have hsin := sin_step_pos (n := N + 1) (by omega)
  have hπM0 : 0 < π / M := div_pos pi_pos hM0
  have hπM : π / M < π := by rw [div_lt_iff₀ hM0]; nlinarith [pi_pos]
  -- logarithms of the consecutive minors
  have h1 : ∀ k, log m ≤ log (L k) + log (L (k + 1)) + 2 * log (sin (step T k)) := by
    intro k
    have hs := sin_pos_of_pos_of_lt_pi (hstep k).1 (hstep k).2.1
    have := log_le_log hmpos (h k (k + 1) (hne k))
    rw [← (hstep k).2.2, log_mul (mul_pos (hL _) (hL _)).ne' (by positivity), log_mul (hL _).ne' (hL _).ne', log_pow] at this
    exact_mod_cast this
  have h2 : (M : ℝ) * log m ≤ ∑ k, (2 * log (L k) + 2 * log (sin (step T k))) := by
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h1 k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hshift fun k => log (L k)] at this
    refine this.trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  -- slack of the tangent inequalities
  let s (k : Fin (N + 1)) : ℝ := log (2 / M) + (L k - 2 / M) / (2 / M) - log (L k)
  let t (k : Fin (N + 1)) : ℝ :=
    log (sin (π / M)) + cos (π / M) / sin (π / M) * (step T k - π / M) - log (sin (step T k))
  have hs0 : ∀ k, 0 ≤ s k := fun k => by
    have := log_le_tangent (show (0 : ℝ) < 2 / M by positivity) (hL k)
    simp only [s]; linarith
  have ht0 : ∀ k, 0 ≤ t k := fun k => by
    have := log_sin_le hπM0 hπM (hstep k).1 (hstep k).2.1
    simp only [t]; linarith
  have h3 : ∑ k, (2 * s k + 2 * t k) = M * log (nu (N + 1)) - ∑ k, (2 * log (L k) + 2 * log (sin (step T k))) := by
    rw [log_nu (by omega)]
    have a1 : ∑ k, (L k - 2 / M) / (2 / M) = 0 := by
      simp only [div_eq_mul_inv _ (2 / M)]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← hM, mul_div_cancel₀ _ hM0.ne', sub_self, zero_mul]
    have a2 : ∑ k, cos (π / M) / sin (π / M) * (step T k - π / M) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hgap, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← hM, mul_div_cancel₀ _ hM0.ne', sub_self, mul_zero]
    have a3 : ∀ x : ℝ, ∑ _k : Fin (N + 1), x = M * x := fun x => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [s, t, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, a1, a2, a3]
    ring
  have h4 : log (nu (N + 1)) ≤ log m := log_le_log hreg hm
  have h5 : M * log (nu (N + 1)) ≤ M * log m := mul_le_mul_of_nonneg_left h4 hM0.le
  have h6 : ∑ k, (2 * s k + 2 * t k) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun k _ => by linarith [hs0 k, ht0 k])
  have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by linarith [hs0 k, ht0 k]).1 h6
  refine ⟨?_, fun k => ?_, fun k => ?_⟩
  · have h8 : M * log m ≤ M * log (nu (N + 1)) := by linarith
    have h9 : log m ≤ log (nu (N + 1)) := le_of_mul_le_mul_left h8 hM0
    exact le_antisymm ((log_le_log_iff hmpos hreg).1 h9) hm
  · by_contra hne
    have := log_lt_tangent (show (0 : ℝ) < 2 / M by positivity) (hL k) hne
    have h8 := h7 k (Finset.mem_univ k)
    have h9 : 0 < s k := by simp only [s]; linarith
    linarith [ht0 k]
  · by_contra hne
    have := log_sin_lt hπM0 hπM (hstep k).1 (hstep k).2.1 hne
    have h8 := h7 k (Finset.mem_univ k)
    have h9 : 0 < t k := by simp only [t]; linarith
    linarith [hs0 k]

theorem angle_eq {N : ℕ} {T : Fin (N + 1) → ℝ} {δ : ℝ} (h : ∀ k, step T k = δ) (k : Fin (N + 1)) :
    T k = T 0 + (k : ℕ) * δ := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    have := h i.castSucc
    rw [step, if_neg (Fin.castSucc_lt_last i).ne, Fin.coeSucc_eq_succ, add_zero] at this
    rw [Fin.val_succ]
    rw [Fin.val_castSucc] at ih
    push_cast
    linarith

/-- Two columns at cyclic distance `d` tie exactly when `d = 1` or `d = n - 1`. -/
theorem sin_tie {n d : ℕ} (hd : 1 ≤ d) (hdn : d + 1 ≤ n) :
    sin (π * d / n) ^ 2 = sin (π / n) ^ 2 ↔ d = 1 ∨ d + 1 = n := by
  have h0 := sin_step_pos (n := n) (by omega)
  have hn0 : (n : ℝ) ≠ 0 := by have : n ≠ 0 := by omega
                               exact_mod_cast this
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have h1 := sin_gt (n := n) (d := d) (by exact_mod_cast (by omega : 1 < d)) (by exact_mod_cast (by omega : d + 1 < n))
    nlinarith
  · rintro (rfl | h)
    · simp
    · have : π * d / n = π - π / n := by
        have : (d : ℝ) = n - 1 := by rw [← h]; push_cast; ring
        rw [this]; field_simp
      rw [this, sin_pi_sub]


/-! ### The upper bound and the equality case -/

theorem nu_nonneg (n : ℕ) : 0 ≤ nu n := by
  rw [nu]; positivity

/-- For fewer than two columns there is no minor, and the infimum over the empty type is `0`. -/
theorem least_of_lt_two (hn : n < 2) (F : Matrix (Fin 2) (Fin n) ℝ) : least F = 0 := by
  have : IsEmpty (Fin 2 ↪o Fin n) := ⟨fun c => by
    have := Fintype.card_le_of_injective c c.injective
    simp at this
    omega⟩
  exact Real.iInf_of_isEmpty _

/-- A Parseval frame with least squared minor at least `ν n > 0`: all norms and gaps are those of the regular frame. -/
theorem rigid {N : ℕ} (hN : 1 ≤ N) (F : Matrix (Fin 2) (Fin (N + 1)) ℝ) (hF : F * Fᴴ = 1)
    (hge : nu (N + 1) ≤ least F) :
    least F = nu (N + 1) ∧ ∃ (ρ θ : Fin (N + 1) → ℝ) (e : Equiv.Perm (Fin (N + 1))), Polar F ρ θ ∧
      (∀ k, ρ k ^ 2 = 2 / ((N + 1 : ℕ) : ℝ)) ∧
      ∀ k, θ (e k) = θ (e 0) + (k : ℕ) * (π / ((N + 1 : ℕ) : ℝ)) := by
  obtain ⟨ρ, θ, h⟩ := exists_polar_frame F
  have hp : 0 < least F := (nu_pos (by omega)).trans_le hge
  have he : StrictMono (θ ∘ Tuple.sort θ) := (Tuple.monotone_sort θ).strictMono_of_injective
    ((h.injective hp).comp (Tuple.sort θ).injective)
  have hrho := h.rho_ne (by omega) hp
  obtain ⟨hval, hL, hstep⟩ := cyclic (L := fun k => ρ (Tuple.sort θ k) ^ 2) (T := θ ∘ Tuple.sort θ) (m := least F) hN
    (fun k => by have := hrho (Tuple.sort θ k); positivity)
    ((Equiv.sum_comp (Tuple.sort θ) fun i => ρ i ^ 2).trans (h.sum_sq hF)) he
    (fun k => h.nonneg _) (fun k => h.lt_pi _) (fun j k hjk => h.le_pair ((Tuple.sort θ).injective.ne hjk)) hge
  refine ⟨hval, ρ, θ, Tuple.sort θ, h, fun k => ?_, angle_eq hstep⟩
  have := hL ((Tuple.sort θ).symm k)
  simpa using this

theorem upper_bound (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F ∈ parseval ℝ 2 n) : least F ≤ nu n := by
  rcases lt_or_ge n 2 with hn | hn
  · rw [least_of_lt_two hn]; exact nu_nonneg n
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    by_contra hcon
    exact hcon (rigid (by omega) F hF (not_le.1 hcon).le).1.le

/-- No `2 × n` Parseval frame has fewer than two columns. -/
theorem two_le_of_parseval (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F ∈ parseval ℝ 2 n) : 2 ≤ n := by
  by_contra hn
  have hF' : F * Fᴴ = 1 := hF
  have h00 := congrFun (congrFun hF' 0) 0
  have h01 := congrFun (congrFun hF' 0) 1
  have h11 := congrFun (congrFun hF' 1) 1
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · simp [Matrix.mul_apply] at h00
  · simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, star_trivial, Matrix.one_apply_eq] at h00 h11
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, star_trivial,
      Matrix.one_apply_ne (by decide)] at h01
    rcases mul_eq_zero.1 h01 with h | h
    · rw [h] at h00; norm_num at h00
    · rw [h] at h11; norm_num at h11

/-- The equality case, for every `n`. -/
theorem equality_case (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F ∈ parseval ℝ 2 n) (hL : least F = nu n) :
    ∃ (R : Matrix (Fin 2) (Fin 2) ℝ) (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℝ),
      R * Rᵀ = 1 ∧ IsSigning ε ∧ ∀ i k, F i k = ε k * (R * regFrame n) i (σ k) := by
  have hn := two_le_of_parseval F hF
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, ρ, θ, e, h, hρ, hθ⟩ := rigid (by omega) F hF hL.ge
  have hM : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hs : 0 < √(2 / ((N + 1 : ℕ) : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(2 / ((N + 1 : ℕ) : ℝ)) ^ 2 = 2 / ((N + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hang : ∀ k, θ k = θ (e 0) + π * ((e.symm k : Fin (N + 1)) : ℕ) / ((N + 1 : ℕ) : ℝ) := fun k => by
    have := hθ (e.symm k)
    rw [Equiv.apply_symm_apply] at this
    rw [this]; ring
  refine ⟨!![cos (θ (e 0)), -sin (θ (e 0)); sin (θ (e 0)), cos (θ (e 0))], e.symm,
    fun k => ρ k / √(2 / ((N + 1 : ℕ) : ℝ)), ?_, fun k => ?_, fun i k => ?_⟩
  · have := sin_sq_add_cos_sq (θ (e 0))
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  · have h1 : (ρ k - √(2 / ((N + 1 : ℕ) : ℝ))) * (ρ k + √(2 / ((N + 1 : ℕ) : ℝ))) = 0 := by
      linear_combination hρ k - hs2
    rcases mul_eq_zero.1 h1 with h2 | h2
    · left; rw [div_eq_one_iff_eq hs.ne']; linarith
    · right; rw [div_eq_iff hs.ne']; linarith
  · have key : ∀ x, ρ k / √(2 / ((N + 1 : ℕ) : ℝ)) * (√(2 / ((N + 1 : ℕ) : ℝ)) * x) = ρ k * x := fun x => by
      field_simp
    have h0 := h.fst k
    have h1 := h.snd k
    rw [hang k, cos_add] at h0
    rw [hang k, sin_add] at h1
    fin_cases i
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, regFrame, Matrix.of_apply, Fin.zero_eta, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
      rw [h0, ← key]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, regFrame, Matrix.of_apply, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
      rw [h1, ← key]; ring

end CenteredTwoRow.Pf
