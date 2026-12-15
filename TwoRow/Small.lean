import TwoRow.Optima

/-! The antipodal pair, the equatorial triangle and the regular tetrahedron. -/
namespace TwoRow
noncomputable section
open Matrix CeilingProof FramesCeiling Finset

theorem constant_bound : Bound (fun _ => 1) 1 1 (-1) := by
  constructor
  · intros
    norm_num
  · intro n p w
    simp
  · intro n p w
    have e (t : ℝ) : 1 + -1*t - (1-t)*1 = 0 := by ring
    simp only [e, mul_zero, sum_const_zero, le_refl]

theorem small_bound {n : ℕ} (hn : 2 ≤ n) (m : ℝ) (h : FeasibleFloor ℂ 2 n m) :
    m ≤ 2 / ((n:ℝ)*(n-1)) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)*(n-1) := mul_pos (by linarith) (by linarith)
  obtain ⟨F,hF,hf⟩ := h
  by_cases hm : 0 ≤ m
  · apply (le_div_iff₀ hp).mpr
    linarith only [constant_bound.frame hF hm hf]
  · exact (le_of_not_ge hm).trans (by positivity)

theorem pair :
    ∃ F : Mat 2 2, F * Fᴴ = 1 ∧ Floor F 1 ∧ ∀ i, energy F i = 1 := by
  let p : Fin 2 → Point := ![⟨1,0,0,by norm_num⟩, ⟨-1,0,0,by norm_num⟩]
  have b : Balanced p (fun _ => 1) := by
    constructor <;> norm_num [Fin.sum_univ_two, p]
  apply of_points p (fun _ => 1) (fun _ => by norm_num) b
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [dot, p]

theorem triangle :
    ∃ F : Mat 2 3, F * Fᴴ = 1 ∧ Floor F (1/3) ∧ ∀ i, energy F i = 2/3 := by
  let u := Real.sqrt (3/4)
  have hu : u^2 = 3/4 := Real.sq_sqrt (by norm_num)
  let p : Fin 3 → Point :=
    ![⟨1,0,0,by norm_num⟩, ⟨-1/2,u,0,by linarith⟩, ⟨-1/2,-u,0,by linarith⟩]
  have b : Balanced p (fun _ => 2/3) := by
    constructor
    · norm_num [nsmul_eq_mul]
    all_goals simp [Fin.sum_univ_succ, p] <;> ring
  apply of_points p (fun _ => 2/3) (fun _ => by norm_num) b
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | simp [dot, p]
  all_goals linarith only [hu]

set_option maxHeartbeats 1200000 in
theorem tetrahedron :
    ∃ F : Mat 2 4, F * Fᴴ = 1 ∧ Floor F (1/6) ∧ ∀ i, energy F i = 1/2 := by
  let u := Real.sqrt (1/3)
  have hu : u^2 = 1/3 := Real.sq_sqrt (by norm_num)
  let p : Fin 4 → Point :=
    ![⟨u,u,u,by linarith⟩, ⟨u,-u,-u,by linarith⟩,
      ⟨-u,u,-u,by linarith⟩, ⟨-u,-u,u,by linarith⟩]
  have b : Balanced p (fun _ => 1/2) := by
    constructor
    · norm_num [nsmul_eq_mul]
    all_goals simp [Fin.sum_univ_succ, p]
  apply of_points p (fun _ => 1/2) (fun _ => by norm_num) b
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | simp [dot, p]
  all_goals linarith only [hu]

theorem M_two : M ℂ 2 2 = 1 := by
  apply sharp (by decide) (feasible_of_witness pair)
  intro t h
  have k := small_bound (by decide) t h
  norm_num at k
  exact k

theorem M_three : M ℂ 2 3 = 1/3 := by
  apply sharp (by decide) (feasible_of_witness triangle)
  intro t h
  have k := small_bound (by decide) t h
  norm_num at k
  linarith

theorem M_four : M ℂ 2 4 = 1/6 := by
  apply sharp (by decide) (feasible_of_witness tetrahedron)
  intro t h
  have k := small_bound (by decide) t h
  norm_num at k
  linarith

end
end TwoRow
