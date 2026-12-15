import TwoRow.Antipodal

/-! Exact octahedral and icosahedral constructions, and deletion to eleven columns. -/
namespace TwoRow
noncomputable section
open Matrix CeilingProof FramesCeiling Finset

theorem octahedron :
    ∃ F : Mat 2 6, F * Fᴴ = 1 ∧ Floor F (1/18) ∧ ∀ i, energy F i = 1/3 := by
  let p : Fin 3 → Point :=
    ![⟨1,0,0,by norm_num⟩, ⟨0,1,0,by norm_num⟩, ⟨0,0,1,by norm_num⟩]
  apply antipodal_frame p (c := 0) (by norm_num) _ (by norm_num) (by norm_num) (by norm_num)
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | simp [dot, p]

set_option maxHeartbeats 3000000 in
theorem ico_axes :
    ∃ p : Fin 6 → Point, ∀ i j, i ≠ j →
      dot (p i) (p j) = Real.sqrt 5 / 5 ∨ dot (p i) (p j) = -(Real.sqrt 5 / 5) := by
  let c := Real.sqrt 5 / 5
  have hc : c^2 = 1/5 := by
    unfold c
    linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hc0 : 0 ≤ c := by unfold c; positivity
  have hc1 : c < 1 := by nlinarith
  let u := Real.sqrt ((1-c)/2)
  let v := Real.sqrt ((1+c)/2)
  have hu : u^2 = (1-c)/2 := Real.sq_sqrt (by linarith)
  have hv : v^2 = (1+c)/2 := Real.sq_sqrt (by linarith)
  have huv : u*v = c := by
    have hs : (u*v)^2 = c^2 := by rw [mul_pow, hu, hv]; nlinarith
    have h0 : 0 ≤ u*v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  let p : Fin 6 → Point :=
    ![⟨0,u,v,by linarith⟩, ⟨0,-u,v,by linarith⟩,
      ⟨v,0,u,by linarith⟩, ⟨v,0,-u,by linarith⟩,
      ⟨u,v,0,by linarith⟩, ⟨-u,v,0,by linarith⟩]
  refine ⟨p, ?_⟩
  intro i j h
  change dot (p i) (p j) = c ∨ dot (p i) (p j) = -c
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
    simp [dot, p, neg_mul, mul_neg, mul_comm v u, huv]
  all_goals left; linarith only [hu, hv]

theorem icosahedron :
    ∃ F : Mat 2 12, F * Fᴴ = 1 ∧ Floor F ((5 - Real.sqrt 5)/360) ∧ ∀ i, energy F i = 1/6 := by
  obtain ⟨p,hp⟩ := ico_axes
  exact antipodal_frame p (by positivity) hp (by norm_num) (by norm_num) (by ring)

theorem eleven_feasible : FeasibleFloor ℂ 2 11 ((5 - Real.sqrt 5)/300) := by
  obtain ⟨F,hF,hf,he⟩ := icosahedron
  let k : Fin (11+1) := 0
  let D : Mat 2 11 := F.submatrix id k.succAbove
  have hd : Floor D ((5 - Real.sqrt 5)/360) := fun c => hf (c.trans (Fin.succAboveOrderEmb k))
  have hm : mass D = 5/6 := by
    rw [show mass D = 1 - energy F k from deletion_mass F hF k, he]
    norm_num
  obtain ⟨G,hG,hg⟩ := normalize_floor D hd (by rw [hm]; norm_num)
  rw [hm, show (5 - Real.sqrt 5)/360/(5/6) = (5 - Real.sqrt 5)/300 by ring] at hg
  exact ⟨G,hG,hg⟩

end
end TwoRow
