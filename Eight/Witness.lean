import Eight.Coordinates
import TwoRow.Lift

/-! A frame in the contact class, with the vertices in cyclic order. -/
namespace Eight
noncomputable section
open TwoRow CeilingProof FramesCeiling Matrix Finset

set_option maxHeartbeats 6500000 in
theorem attains : ∃ F : Mat 2 8, F * Fᴴ = 1 ∧
    minDet F (by decide) = target ∧ Pattern F target := by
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
    ![⟨r,0,z,by linarith⟩, ⟨u,u,-z,by linarith⟩,
      ⟨0,r,z,by linarith⟩, ⟨-u,u,-z,by linarith⟩,
      ⟨-r,0,z,by linarith⟩, ⟨-u,-u,-z,by linarith⟩,
      ⟨0,-r,z,by linarith⟩, ⟨u,-u,-z,by linarith⟩]
  have b : Balanced p (fun _ => 1/4) := by
    constructor
    · norm_num [nsmul_eq_mul]
    all_goals simp [Fin.sum_univ_succ, p]
  have sep : ∀ i j, i ≠ j → dot (p i) (p j) ≤ c := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
      simp [dot, p, neg_mul, mul_neg, mul_comm u r, hru, ← pow_two, hr, hu, hz]
    all_goals linarith only [hc, hc1, hr, hu, hz, hru]
  have edges : ∀ i, dot (p i) (p (i+1)) = c ∧ dot (p i) (p (i+2)) = c := by
    intro i
    fin_cases i <;> constructor
    · change dot (p 0) (p 1) = c
      simp [dot,p]
      linarith only [hr,hu,hz,hru]
    · change dot (p 0) (p 2) = c
      simp [dot,p]
      linarith only [hr,hu,hz,hru]
    · change dot (p 1) (p 2) = c
      simp [dot,p]
      linarith only [hr,hu,hz,hru]
    · change dot (p 1) (p 3) = c
      simp [dot,p]
      linarith only [hr,hu,hz,hru]
    · change dot (p 2) (p 3) = c
      simp [dot,p]
      linarith only [hr,hu,hz,hru]
    · change dot (p 2) (p 4) = c
      simp [dot,p]
      linarith only [hr,hu,hz,hru]
    · change dot (p 3) (p 4) = c
      simp [dot,p]
      linarith only [hr,hu,hz,hru]
    · change dot (p 3) (p 5) = c
      simp [dot,p]
      linarith only [hr,hu,hz,hru]
    · change dot (p 4) (p 5) = c
      simp [dot,p]
      linarith only [hr,hu,hz,hru]
    · change dot (p 4) (p 6) = c
      simp [dot,p]
      linarith only [hr,hu,hz,hru]
    · change dot (p 5) (p 6) = c
      simp [dot,p]
      linarith only [hr,hu,hz,hru]
    · change dot (p 5) (p 7) = c
      simp [dot,p]
      linarith only [hr,hu,hz,hru]
    · change dot (p 6) (p 7) = c
      simp [dot,p]
      linarith only [hr,hu,hz,hru]
    · change dot (p 6) (p 0) = c
      simp [dot,p]
      linarith only [hr,hu,hz,hru]
    · change dot (p 7) (p 0) = c
      simp [dot,p]
      linarith only [hr,hu,hz,hru]
    · change dot (p 7) (p 1) = c
      simp [dot,p]
      linarith only [hr,hu,hz,hru]
  choose s t hs' using fun i => column_of_sphere (p i) (by norm_num : (0:ℝ) < 1/4)
  let F : Mat 2 8 := Matrix.of ![s,t]
  have hl : ∀ i, Lifts (F 0 i) (F 1 i) (1/4) (p i) := hs'
  have hp : F * Fᴴ = 1 := parseval_of_balance hl b
  have e : 2*target = (1/4)*(1/4)*(1-c) := by unfold target c; ring
  have hf : Floor F target := by
    apply (floor_iff_pairs F target).mpr
    intro i j h
    have H := (hl i).det (hl j)
    linarith only [H, e, sep i j h]
  have heq (i j : Fin 8) (hj : dot (p i) (p j) = c) : minor F i j = target := by
    rw [minor_eq]
    have H := (hl i).det (hl j)
    rw [hj] at H
    linarith only [H,e]
  have pat : Pattern F target :=
    ⟨Equiv.refl _,fun i => ⟨heq _ _ (edges i).1,heq _ _ (edges i).2⟩⟩
  refine ⟨F,hp,le_antisymm ?_ (le_min F (by decide) _ hf),pat⟩
  have pair := (floor_iff_pairs F _).mp (min_le F (by decide)) 0 1 (by decide)
  rw [← minor_eq,heq 0 1 (edges 0).1] at pair
  exact pair

end
end Eight
