import TwoRow.Lift

/-! The equal-weight square antiprism on eight sites. -/
namespace TwoRow
noncomputable section
open Matrix CeilingProof FramesCeiling Finset

set_option maxHeartbeats 4500000 in
theorem antiprism :
    ∃ F : Mat 2 8, F * Fᴴ = 1 ∧ Floor F ((4 - Real.sqrt 2)/112) ∧ ∀ i, energy F i = 1/4 := by
  let c := (2 * Real.sqrt 2 - 1) / 7
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hc : 0 < c := by unfold c; nlinarith [Real.sqrt_nonneg 2]
  have hc1 : c < 1 := by unfold c; nlinarith
  let z := Real.sqrt c
  let r := Real.sqrt (1-c)
  let u := r * Real.sqrt 2 / 2
  have hz : z^2 = c := Real.sq_sqrt hc.le
  have hr : r^2 = 1-c := Real.sq_sqrt (by linarith)
  have hu : u^2 = (1-c)/2 := by
    unfold u
    rw [div_pow, mul_pow, hr, hs]
    ring
  have hru : r*u = 2*c := by
    unfold u
    rw [← mul_div_assoc, ← mul_assoc, ← pow_two, hr]
    unfold c
    linarith only [hs]
  let p : Fin 8 → Point :=
    ![⟨r,0,z,by linarith⟩, ⟨0,r,z,by linarith⟩,
      ⟨-r,0,z,by linarith⟩, ⟨0,-r,z,by linarith⟩,
      ⟨u,u,-z,by linarith⟩, ⟨-u,u,-z,by linarith⟩,
      ⟨-u,-u,-z,by linarith⟩, ⟨u,-u,-z,by linarith⟩]
  have b : Balanced p (fun _ => 1/4) := by
    constructor
    · norm_num [nsmul_eq_mul]
    all_goals simp [Fin.sum_univ_succ, p]
  have sep : ∀ i j, i ≠ j → dot (p i) (p j) ≤ c := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
      simp [dot, p, neg_mul, mul_neg, mul_comm u r, hru, ← pow_two, hr, hu, hz]
    all_goals linarith only [hc, hc1, hr, hu, hz, hru]
  apply of_points p (fun _ => 1/4) (fun _ => by norm_num) b
  intro i j h
  have e : 2*((4 - Real.sqrt 2)/112) = (1/4)*(1/4)*(1-c) := by unfold c; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (sep i j h) _) (by norm_num)

end
end TwoRow
