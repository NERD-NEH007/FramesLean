import Eight.Determination
import Eight.TwinBlock

/-! Bind the four-pair obstruction to the census and to unrestricted maximizing frames. -/
namespace Eight.Twin
open Masks Checker

def chosen (e : Row) : Bool := [115,131,136].contains e.1
def removed := Cap.pending.filter chosen
def pending := Cap.pending.filter fun e => !chosen e
def rows : List Row := (0,Census.anti) :: pending

def order (e : Row) : Site → Site :=
  if e.1 = 115 then ![1,5,3,7,0,2,4,6]
  else if e.1 = 131 then ![1,3,5,7,0,6,2,4]
  else ![0,2,5,7,1,6,3,4]

def test (e : Row) : Bool :=
  decide (∀ i j, order e i = order e j → i = j) &&
    @decide (Links (fun i j => edge e.2 (order e i) (order e j) = true)) (by unfold Links; infer_instance)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem counts :
    removed.map Prod.fst = [115,131,136] ∧ removed.all test = true ∧
    pending.length = 102 ∧ rows.length = 103 ∧
    (pending.filter (fun e => degreeSum e == 24)).length = 2 ∧
    (pending.filter (fun e => degreeSum e == 26)).length = 11 ∧
    (pending.filter (fun e => degreeSum e == 28)).length = 35 ∧
    (pending.filter (fun e => degreeSum e == 30)).length = 38 ∧
    (pending.filter (fun e => degreeSum e == 32)).length = 16 := by decide +kernel

theorem exclude {X : Stationary} (s : X.Screen) (e : Row) (he : e ∈ removed) :
    ¬ Realizes X e.2 := by
  rintro ⟨σ,g⟩
  have t := List.all_eq_true.mp counts.2.1 e he
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at t
  have inj : Function.Injective (order e) := fun {i j} => t.1 i j
  let τ : Equiv.Perm Site := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  apply forbidden s (τ.trans σ)
  have l : Links (fun i j => edge e.2 (order e i) (order e j) = true) := t.2
  exact l.map (fun i j => (g _ _).mp)

theorem keep {X : Stationary} (s : X.Screen) {e : Row} (he : e ∈ Cap.pending)
    (g : Realizes X e.2) : e ∈ pending := by
  have f : chosen e ≠ true := fun k => exclude s e (List.mem_filter.mpr ⟨he,k⟩) g
  exact List.mem_filter.mpr ⟨he,by simpa using f⟩

noncomputable section
open Matrix FramesCeiling CeilingProof

theorem no_links (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) (σ : Equiv.Perm Site) :
    ¬ Links (fun i j => minor F (σ i) (σ j) = M ℂ 2 8) := by
  obtain ⟨X,_,eq,s⟩ := maximizer_structure F hf hm
  intro h
  apply forbidden s σ
  refine h.map (fun i j a => ?_)
  have p : 0 < M ℂ 2 8 := opt_pos
  exact mul_right_cancel₀ p.ne' ((eq _ _).trans (a.trans (one_mul _).symm))

theorem matrix_exclusion (e : Row) (he : e ∈ removed) (F : Mat 2 8) (σ : Equiv.Perm Site) :
    ¬ Seed.Fits e F σ := by
  intro f
  obtain ⟨P,p,s,_⟩ := f.witness
  exact exclude s e he ⟨P.order,p⟩

theorem classification (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) :
    ∃ e ∈ rows, ∃ σ : Equiv.Perm Site, ∀ i j,
      edge e.2 i j = true ↔ minor F (σ i) (σ j) = M ℂ 2 8 := by
  obtain ⟨e,he,σ,g⟩ := Census.classification F hf hm
  rcases List.mem_cons.mp he with rfl|m
  · exact ⟨_,List.mem_cons_self,σ,g⟩
  obtain ⟨P,p,s,_⟩ := Seed.Fits.witness (e := e) (σ := σ) (F := F) ⟨hf,hm,g⟩
  exact ⟨e,List.mem_cons_of_mem _ (keep s m ⟨P.order,p⟩),σ,g⟩

theorem residual (bad : (4-Real.sqrt 2)/112 < M ℂ 2 8) :
    ∃ X : Stationary, X.StrongScreen ∧ X.Triconnected ∧ 31250/753 < X.S ∧
      X.S < 32+8*Real.sqrt 2 ∧ ¬ X.HasCycle ∧ Cap.Tight X ∧
      Sparse X ∧ ∃ e ∈ pending, Realizes X e.2 := by
  obtain ⟨X,h,t,l,u,n,a,z,e,m,g⟩ := Census.residual bad
  exact ⟨X,h,t,l,u,n,a,z,e,keep h.toScreen m g,g⟩

theorem sharp
    (excludeAll : ∀ X : Stationary, X.StrongScreen → X.Triconnected → 31250/753 < X.S →
      X.S < 32+8*Real.sqrt 2 → ¬ X.HasCycle → Cap.Tight X → Sparse X →
      ∀ e ∈ pending, ¬ Realizes X e.2) :
    M ℂ 2 8 = (4-Real.sqrt 2)/112 :=
  Census.sharp fun X s t l u n a z e m g =>
    excludeAll X s t l u n a z e (keep s.toScreen m g) g

theorem matrix_residual (bad : (4-Real.sqrt 2)/112 < M ℂ 2 8)
    (F : Mat 2 8) (hf : F * Fᴴ = 1) (hm : minDet F (by decide) = M ℂ 2 8) :
    ∃ e ∈ pending, ∃ σ : Equiv.Perm Site, Seed.Fits e F σ := by
  obtain ⟨e,m,σ,f⟩ := Census.matrix_residual bad F hf hm
  obtain ⟨P,p,s,_⟩ := f.witness
  exact ⟨e,keep s m ⟨P.order,p⟩,σ,f⟩

theorem sharp_matrix
    (bound : ∀ e ∈ pending, ∀ F : Mat 2 8, ∀ σ : Equiv.Perm Site, Seed.Fits e F σ →
      minDet F (by decide) ≤ (4-Real.sqrt 2)/112) :
    M ℂ 2 8 = (4-Real.sqrt 2)/112 := by
  apply Census.sharp_matrix
  intro e m F σ f
  obtain ⟨P,p,s,_⟩ := f.witness
  exact bound e (keep s m ⟨P.order,p⟩) F σ f

end
end Eight.Twin
