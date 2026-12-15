import Eight.Tree129
import Eight.Tree130
import Eight.Tree137
import Eight.Tree138
import Eight.Tree139
import Eight.Tree140
import Eight.Tree141

/-! Bind the verified trees to the previous catalog and the original frame objective. -/
namespace Eight.Checker
noncomputable section
open Masks Matrix FramesCeiling CeilingProof

def doneRow (e : Row) := [129,130,137,138,139,140,141].contains e.1
def closedRows := pendingRows.filter doneRow
def openRows := pendingRows.filter (fun e => !doneRow e)

set_option maxRecDepth 16384 in
theorem identify : closedRows = [(129,mask129),(130,mask130),(137,mask137),(138,mask138),(139,mask139),
    (140,mask140),(141,mask141)] ∧ openRows.length = 123 := by decide +kernel

theorem closed_exclusion {X : Stationary} (h : X.RowBounds) (e : Row) (he : e ∈ closedRows) :
    ¬ Realizes X e.2 := by
  rw [identify.1] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sound _ checked129 h
  · exact sound _ checked130 h
  · exact sound _ checked137 h
  · exact sound _ checked138 h
  · exact sound _ checked139 h
  · exact sound _ checked140 h
  exact sound _ checked141 h

theorem closed_matrix (A : Mat 2 8) (hf : A * Aᴴ = 1)
    (hm : minDet A (by decide) = M ℂ 2 8) (e : Row) (he : e ∈ closedRows) :
    ¬ ∃ σ : Equiv.Perm Site, ∀ i j, edge e.2 i j = true ↔ minor A (σ i) (σ j) = M ℂ 2 8 := by
  obtain ⟨X,_,eq,h⟩ := strong_structure A hf hm
  rintro ⟨σ,c⟩
  apply closed_exclusion h.bounds e he
  refine ⟨σ,?_⟩
  intro i j
  rw [c,← eq]
  have p : 0 < M ℂ 2 8 := opt_pos
  exact ⟨fun k => mul_right_cancel₀ p.ne' (k.trans (one_mul _).symm),fun k => by rw [k,one_mul]⟩

theorem certified_residual (bad : (4 - Real.sqrt 2)/112 < M ℂ 2 8) :
    ∃ X : Stationary, X.StrongScreen ∧ X.Triconnected ∧ 31250/753 < X.S ∧
      X.S < 32+8*Real.sqrt 2 ∧ ¬ X.HasCycle ∧
      (¬ InCatalog X ∨ ∃ e ∈ openRows, Realizes X e.2) := by
  obtain ⟨X,h,t,l,u,n,c⟩ := triple_residual bad
  refine ⟨X,h,t,l,u,n,?_⟩
  rcases c with out|⟨e,he,r⟩
  · exact .inl out
  have no : doneRow e ≠ true := fun k => closed_exclusion h.bounds e (List.mem_filter.mpr ⟨he,k⟩) r
  exact .inr ⟨e,List.mem_filter.mpr ⟨he,by simp [no]⟩,r⟩

theorem sharp_of_certificates
    (cover : ∀ X : Stationary, X.StrongScreen → X.Triconnected → 31250/753 < X.S →
      X.S < 32+8*Real.sqrt 2 → ¬ X.HasCycle → InCatalog X)
    (exclude : ∀ X : Stationary, X.StrongScreen → X.Triconnected → 31250/753 < X.S →
      X.S < 32+8*Real.sqrt 2 → ¬ X.HasCycle → ∀ e ∈ openRows, ¬ Realizes X e.2) :
    M ℂ 2 8 = (4 - Real.sqrt 2)/112 := by
  refine le_antisymm (le_of_not_gt ?_) global_bounds.1
  intro bad
  obtain ⟨X,h,t,l,u,n,c⟩ := certified_residual bad
  obtain ⟨e,he,r⟩ := c.resolve_left (not_not.mpr (cover X h t l u n))
  exact exclude X h t l u n e he r

end
end Eight.Checker
