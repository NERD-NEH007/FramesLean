import FriedmanSaddle.ProofData

/-!
`A0` is a saddle: strict local minimum along `W`, strict local maximum along `J`, and the two consequences.
-/
namespace FriedmanSaddle.Work
open Matrix Filter Topology

theorem along_W_pf : ∀ᶠ s in 𝓝[≠] (0 : ℝ), logL uStar A0 < logL uStar (A0 + s • W) := by
  have := strict_min (critical_pf W) second_W_pf (by norm_num)
  simpa only [zero_smul, add_zero] using this

theorem along_J_pf : ∀ᶠ s in 𝓝[≠] (0 : ℝ), logL uStar (A0 + s • J) < logL uStar A0 := by
  have := strict_max (critical_pf J) second_J_pf (by norm_num)
  simpa only [zero_smul, add_zero] using this

theorem tendsto_line (V : Matrix (Fin 3) (Fin 3) ℝ) : Tendsto (fun s : ℝ => A0 + s • V) (𝓝[≠] 0) (𝓝 A0) := by
  have h : Continuous fun s : ℝ => A0 + s • V := continuous_const.add (continuous_id.smul continuous_const)
  have := h.tendsto 0
  rw [zero_smul, add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem not_extremum_pf : ¬ IsLocalMax (logL uStar) A0 ∧ ¬ IsLocalMin (logL uStar) A0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨s, h1, h2⟩ := (((tendsto_line W).eventually h).and along_W_pf).exists
    exact absurd h2 (not_lt.2 h1)
  · obtain ⟨s, h1, h2⟩ := (((tendsto_line J).eventually h).and along_J_pf).exists
    exact absurd h2 (not_lt.2 h1)

theorem log_Lfun (u : Fin 20 → ℕ) (A : Matrix (Fin 3) (Fin 3) ℝ) (h : ∀ k, minor k A ≠ 0) :
    0 < Lfun u A ∧ Real.log (Lfun u A) = logL u A := by
  have hQ : 0 < Qsum A := sumSq_pos (fun k => minor k A) h
  have hp : ∀ k, 0 < minor k A ^ (2 * u k) := fun k => by
    rw [pow_mul]
    have := h k
    positivity
  have hP : 0 < ∏ k, minor k A ^ (2 * u k) := Finset.prod_pos fun k _ => hp k
  refine ⟨div_pos hP (pow_pos hQ _), ?_⟩
  rw [Lfun, Real.log_div hP.ne' (pow_pos hQ _).ne', Real.log_prod (fun k _ => (hp k).ne'), Real.log_pow, logL]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_mul, Real.log_pow]

theorem continuous_minor (k : Fin 20) : Continuous (minor k) := by
  unfold minor
  refine Continuous.matrix_det (Continuous.matrix_submatrix ?_ _ _)
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [chart] <;> fun_prop

theorem not_localMax_L_pf : ¬ IsLocalMax (Lfun uStar) A0 := by
  intro h
  refine not_extremum_pf.1 ?_
  have hA : ∀ k, minor k A0 ≠ 0 := fun k => by rw [minor_A0]; exact p0_ne k
  have hne : ∀ᶠ A in 𝓝 A0, ∀ k, minor k A ≠ 0 :=
    Filter.eventually_all.2 fun k => (continuous_minor k).continuousAt.eventually_ne (hA k)
  filter_upwards [h, hne] with A h1 h2
  rw [← (log_Lfun uStar A h2).2, ← (log_Lfun uStar A0 hA).2]
  exact Real.log_le_log (log_Lfun uStar A h2).1 h1

end FriedmanSaddle.Work
