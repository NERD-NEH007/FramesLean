import Eight.Wheel

/-! Six further mask exclusions by local witnesses. -/
namespace Eight.Rim
open Masks Checker

def clique (m : Mask) (a b c d : Site) : Bool :=
  edge m a b && edge m a c && edge m b c && edge m a d && edge m b d && edge m c d

def rim (m : Mask) (o a b c d x : Site) : Bool :=
  edge m o a && edge m o b && edge m o c && edge m o d && edge m o x &&
    edge m a b && edge m b c && edge m a d && edge m d c &&
    decide (a ≠ c ∧ d ≠ b ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d)

def blocked (e : Row) : Bool :=
  clique e.2 0 5 6 7 || clique e.2 0 3 4 5 || rim e.2 5 1 2 3 4 6 || rim e.2 4 0 5 6 7 3

def removed := openRows.filter blocked
def pending := openRows.filter (fun e => !blocked e)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem counts : removed.map Prod.fst = [163,164,165,184,185,196] ∧ pending.length = 117 ∧
    (pending.filter (fun e => degreeSum e == 24)).length = 2 ∧
    (pending.filter (fun e => degreeSum e == 26)).length = 11 ∧
    (pending.filter (fun e => degreeSum e == 28)).length = 37 ∧
    (pending.filter (fun e => degreeSum e == 30)).length = 45 ∧
    (pending.filter (fun e => degreeSum e == 32)).length = 22 := by decide +kernel

theorem forbid {X : Stationary} (s : X.Screen) (e : Row) (h : blocked e = true) :
    ¬ Realizes X e.2 := by
  rintro ⟨σ,q⟩
  have bad (a b c d : Site) (p : clique e.2 a b c d = true) : False := by
    simp only [clique,Bool.and_eq_true,q] at p
    obtain ⟨⟨⟨⟨⟨ab,ac⟩,bc⟩,ad⟩,bd⟩,cd⟩ := p
    exact s.no_four _ _ _ _ ab ac bc ad bd cd
  have bad' (o a b c d x : Site) (p : rim e.2 o a b c d x = true) : False := by
    simp only [rim,Bool.and_eq_true,q,decide_eq_true_eq] at p
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨oa,ob⟩,oc⟩,od⟩,ox⟩,ab⟩,bc⟩,ad⟩,dc⟩,ac,db,xa,xb,xc,xd⟩ := p
    exact wheel s oa ob oc od ox ab bc ad dc (σ.injective.ne ac) (σ.injective.ne db)
      (σ.injective.ne xa) (σ.injective.ne xb) (σ.injective.ne xc) (σ.injective.ne xd)
  simp only [blocked,Bool.or_eq_true] at h
  rcases h with ((p|p)|p)|p
  · exact bad _ _ _ _ p
  · exact bad _ _ _ _ p
  · exact bad' _ _ _ _ _ _ p
  exact bad' _ _ _ _ _ _ p

noncomputable section
open Matrix FramesCeiling CeilingProof

theorem rim_matrix (A : Mat 2 8) (hf : A * Aᴴ = 1)
    (hm : minDet A (by decide) = M ℂ 2 8) (e : Row) (he : e ∈ removed) :
    ¬ ∃ σ : Equiv.Perm Site, ∀ i j, edge e.2 i j = true ↔ minor A (σ i) (σ j) = M ℂ 2 8 := by
  obtain ⟨X,_,eq,h⟩ := strong_structure A hf hm
  rintro ⟨σ,c⟩
  apply forbid h.toScreen e (List.mem_filter.mp he).2
  refine ⟨σ,?_⟩
  intro i j
  rw [c,← eq]
  have p : 0 < M ℂ 2 8 := opt_pos
  exact ⟨fun k => mul_right_cancel₀ p.ne' (k.trans (one_mul _).symm),fun k => by rw [k,one_mul]⟩

theorem residual (bad : (4-Real.sqrt 2)/112 < M ℂ 2 8) :
    ∃ X : Stationary, X.StrongScreen ∧ X.Triconnected ∧ 31250/753 < X.S ∧
      X.S < 32+8*Real.sqrt 2 ∧ ¬ X.HasCycle ∧
      (¬ InCatalog X ∨ (Sparse X ∧ ∃ e ∈ pending, Realizes X e.2)) := by
  obtain ⟨X,h,t,l,u,n,c⟩ := sparse_residual bad
  refine ⟨X,h,t,l,u,n,?_⟩
  rcases c with out|⟨z,e,he,r⟩
  · exact .inl out
  have neg : blocked e ≠ true := fun b => forbid h.toScreen e b r
  exact .inr ⟨z,e,List.mem_filter.mpr ⟨he,by simp [neg]⟩,r⟩

theorem sharp
    (cover : ∀ X : Stationary, X.StrongScreen → X.Triconnected → 31250/753 < X.S →
      X.S < 32+8*Real.sqrt 2 → ¬ X.HasCycle → InCatalog X)
    (exclude : ∀ X : Stationary, X.StrongScreen → X.Triconnected → 31250/753 < X.S →
      X.S < 32+8*Real.sqrt 2 → ¬ X.HasCycle → Sparse X → ∀ e ∈ pending, ¬ Realizes X e.2) :
    M ℂ 2 8 = (4 - Real.sqrt 2)/112 := by
  refine le_antisymm (le_of_not_gt ?_) global_bounds.1
  intro bad
  obtain ⟨X,h,t,l,u,n,c⟩ := residual bad
  obtain ⟨z,e,he,r⟩ := c.resolve_left (not_not.mpr (cover X h t l u n))
  exact exclude X h t l u n z e he r

end
end Eight.Rim
