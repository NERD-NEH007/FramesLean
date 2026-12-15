import Eight.Coordinates
import Eight.Order

/-! Sharp bound under the presence of a squared eight-cycle of minimizing pairs. -/
namespace Eight
noncomputable section
open TwoRow CeilingProof FramesCeiling Matrix Finset

theorem pattern_bound (F : Mat 2 8) (hf : F * Fᴴ = 1) {m : ℝ}
    (hmn : Floor F m) (h : Pattern F m) : m ≤ target := by
  by_cases hm : 0 < m
  · obtain ⟨σ,hs⟩ := h
    obtain ⟨p,he,hsum⟩ := raw_coords F hf hm σ
    have hz (i : Fin 8) : D (p i) (p i) = 0 := by
      apply mul_right_cancel₀ hm.ne'
      rw [he,zero_mul]
      simp [minor, mul_comm (F 1 (σ i)) (F 0 (σ i))]
    have hp (i j : Fin 8) (hij : i ≠ j) : 1 ≤ D (p i) (p j) := by
      apply (mul_le_mul_iff_left₀ hm).mp
      rw [one_mul,he,minor_eq]
      exact (floor_iff_pairs F m).mp hmn _ _ (σ.injective.ne hij)
    have ht (i : Fin 8) : D (p i) (p (i+1)) = 1 ∧ D (p i) (p (i+2)) = 1 := by
      constructor
      · apply mul_right_cancel₀ hm.ne'
        rw [he,one_mul]
        exact (hs i).1
      · apply mul_right_cancel₀ hm.ne'
        rw [he,one_mul]
        exact (hs i).2
    have hcost := mul_le_mul_of_nonneg_right (ordered_bound p hz hp ht).1 hm.le
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 32+8*Real.sqrt 2)).mp
    linarith only [hcost,hsum,inverse_target]
  · exact (le_of_not_gt hm).trans target_pos.le

theorem contact_upper (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (h : Pattern F (minDet F (by decide))) :
    minDet F (by decide) ≤ (4 - Real.sqrt 2)/112 :=
  pattern_bound F hf (min_le F (by decide)) h

theorem exact_readings (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hmn : Floor F target) (σ : Equiv.Perm (Fin 8))
    (hs : ∀ i, minor F (σ i) (σ (i+1)) = target ∧ minor F (σ i) (σ (i+2)) = target) :
    ∀ i, minor F (σ i) (σ (i+3)) = (1 + Real.sqrt 2)*target ∧
      minor F (σ i) (σ (i+4)) = 2*target := by
  have hm := target_pos
  obtain ⟨p,he,hsum⟩ := raw_coords F hf hm σ
  have hz (i : Fin 8) : D (p i) (p i) = 0 := by
    apply mul_right_cancel₀ hm.ne'
    rw [he,zero_mul]
    simp [minor, mul_comm (F 1 (σ i)) (F 0 (σ i))]
  have hp (i j : Fin 8) (hij : i ≠ j) : 1 ≤ D (p i) (p j) := by
    apply (mul_le_mul_iff_left₀ hm).mp
    rw [one_mul,he,minor_eq]
    exact (floor_iff_pairs F target).mp hmn _ _ (σ.injective.ne hij)
  have ht (i : Fin 8) : D (p i) (p (i+1)) = 1 ∧ D (p i) (p (i+2)) = 1 := by
    constructor
    · apply mul_right_cancel₀ hm.ne'
      rw [he,one_mul]
      exact (hs i).1
    · apply mul_right_cancel₀ hm.ne'
      rw [he,one_mul]
      exact (hs i).2
  have eq : (∑ i, ∑ j, D (p i) (p j)) ≤ 2*(32+8*Real.sqrt 2) := by
    apply (mul_le_mul_iff_left₀ hm).mp
    rw [hsum,mul_assoc,inverse_target,mul_one]
  intro i
  obtain ⟨h3,h4⟩ := (ordered_bound p hz hp ht).2 eq i
  rw [← he,← he,h3,h4]
  exact ⟨rfl,rfl⟩

end
end Eight
