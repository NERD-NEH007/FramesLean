import Eight.Upper
import Eight.Witness
import Eight.Integer
import Strict37.Compact

/-! Main statements and the precise outstanding condition for global sharpness. -/
namespace Eight
noncomputable section
open TwoRow CeilingProof FramesCeiling Matrix

def contactFloors : Set ℝ :=
  {m | ∃ F : Mat 2 8, F * Fᴴ = 1 ∧ Floor F m ∧ Pattern F m}

theorem contact_maximum : IsGreatest contactFloors ((4 - Real.sqrt 2)/112) := by
  obtain ⟨F,hf,he,hp⟩ := attains
  constructor
  · refine ⟨F,hf,?_,hp⟩
    intro c
    exact he.ge.trans (min_le F (by decide) c)
  · rintro m ⟨G,hG,hm,hh⟩
    exact pattern_bound G hG hm hh

theorem global_bounds : (4 - Real.sqrt 2)/112 ≤ M ℂ 2 8 ∧ M ℂ 2 8 < 753/31250 := by
  obtain ⟨G,hg,hm⟩ := Strict37.M_attained (by decide : 2 ≤ 8)
  exact ⟨eight_lower,hm.ge.trans_lt (frame_cut G hg)⟩

theorem strict_improvement : (753:ℝ)/31250 < 137/5684 := by norm_num

/-- The only additional global result required here is existence of a maximizer
whose graph of minimizing pairs contains the square of an eight-cycle. -/
def HasPatternOptimizer : Prop :=
  ∃ F : Mat 2 8, F * Fᴴ = 1 ∧ minDet F (by decide) = M ℂ 2 8 ∧ Pattern F (M ℂ 2 8)

theorem global_iff :
    M ℂ 2 8 = (4 - Real.sqrt 2)/112 ↔ HasPatternOptimizer := by
  constructor
  · intro h
    obtain ⟨F,hf,he,hp⟩ := attains
    exact ⟨F,hf,he.trans h.symm,by rw [h]; exact hp⟩
  · rintro ⟨F,hf,he,hp⟩
    apply le_antisymm _ eight_lower
    rw [← he] at hp ⊢
    exact contact_upper F hf hp

/-- A strictly better frame would imply an actual optimizer outside the cycle class. -/
theorem reduction (h : (4 - Real.sqrt 2)/112 < M ℂ 2 8) :
    ∃ F : Mat 2 8, F * Fᴴ = 1 ∧ minDet F (by decide) = M ℂ 2 8 ∧
      (4 - Real.sqrt 2)/112 < minDet F (by decide) ∧ minDet F (by decide) < 753/31250 ∧
      ¬ Pattern F (minDet F (by decide)) := by
  obtain ⟨F,hF,he⟩ := Strict37.M_attained (by decide : 2 ≤ 8)
  have hh : target < minDet F (by decide) := by rw [he]; exact h
  exact ⟨F,hF,he,hh,frame_cut F hF,fun hp => hh.not_ge (contact_upper F hF hp)⟩

end
end Eight
