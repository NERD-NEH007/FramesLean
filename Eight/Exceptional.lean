import Eight.Leaves

/-! The exceptional row with an extra contact cannot be optimal.
The other exceptional row realizes exactly the antiprism contact graph. -/
namespace Eight.Census
noncomputable section
open Masks Checker Matrix FramesCeiling CeilingProof

def anti : Mask := [180,120,209,226,71,139,30,45]
def extra : Mask := [180,120,209,226,71,139,158,109]

theorem exceptional_rows : exceptional = [anti,extra] := rfl

def Matches (F : Mat 2 8) (m : Mask) : Prop :=
  ∃ σ : Equiv.Perm Site, ∀ i j, edge m i j = true ↔ minor F (σ i) (σ j) = M ℂ 2 8

theorem convert {X : Stationary} {m : Mask} {F : Mat 2 8}
    (eq : ∀ i j, X.d i j * M ℂ 2 8 = minor F i j) (r : Realizes X m) : Matches F m := by
  obtain ⟨σ,e⟩ := r
  refine ⟨σ,?_⟩
  intro i j
  rw [e,← eq]
  have p : 0 < M ℂ 2 8 := opt_pos
  exact ⟨fun h => by rw [h,one_mul],fun h => mul_right_cancel₀ p.ne' (h.trans (one_mul _).symm)⟩

theorem pattern_of_exceptional {F : Mat 2 8} {m : Mask} (hm : m ∈ exceptional)
    (σ : Equiv.Perm Site)
    (e : ∀ i j, edge m i j = true ↔ minor F (σ i) (σ j) = M ℂ 2 8) :
    ∀ i, minor F ((cyclePerm.trans σ) i) ((cyclePerm.trans σ) (i+1)) = M ℂ 2 8 ∧
         minor F ((cyclePerm.trans σ) i) ((cyclePerm.trans σ) (i+2)) = M ℂ 2 8 := by
  have r := of_decide_eq_true (List.all_eq_true.mp verified_cycles _ hm)
  exact fun i => ⟨(e _ _).mp (r i).1,(e _ _).mp (r i).2⟩

theorem extra_impossible (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) : ¬ Matches F extra := by
  rintro ⟨σ,e⟩
  have pattern := pattern_of_exceptional (F := F) (m := extra) (by decide) σ e
  have sharp : M ℂ 2 8 = target := global_iff.mpr ⟨F,hf,hm,_,pattern⟩
  have floor : Floor F target := fun c => (hm.trans sharp).ge.trans (min_le F (by decide) c)
  rw [sharp] at pattern
  have d := (exact_readings F hf floor (cyclePerm.trans σ) pattern 3).2
  change minor F (σ 6) (σ 7) = 2*target at d
  have t := ((e 6 7).mp (by decide)).trans sharp
  linarith only [d,t,target_pos]

def rows : List Row := (0,anti) :: Cap.pending

theorem matrix_of_covered {X : Stationary} (cov : Covered X) {F : Mat 2 8}
    (hf : F * Fᴴ = 1) (hm : minDet F (by decide) = M ℂ 2 8)
    (eq : ∀ i j, X.d i j * M ℂ 2 8 = minor F i j) :
    ∃ e ∈ rows, Matches F e.2 := by
  rcases cov with ⟨e,he,r⟩|⟨m,hm',r⟩
  · exact ⟨e,List.mem_cons_of_mem _ he,convert eq r⟩
  rw [exceptional_rows] at hm'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm'
  rcases hm' with rfl|rfl
  · exact ⟨_,List.mem_cons_self,convert eq r⟩
  exact (extra_impossible F hf hm (convert eq r)).elim

theorem catalog_of_covered {X : Stationary} (h : Covered X) : InCatalog X := by
  rcases h with ⟨e,he,r⟩|x
  · have a : e ∈ Rim.pending := (List.mem_filter.mp he).1
    have b : e ∈ openRows := (List.mem_filter.mp a).1
    have c : e ∈ pendingRows := (List.mem_filter.mp b).1
    exact .inr (.inr ⟨e,(List.mem_filter.mp c).1,r⟩)
  exact .inr (.inl x)

end
end Eight.Census
