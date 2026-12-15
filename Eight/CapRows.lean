import Eight.DegreeCap

/-! Degree screen on the 117-mask list. -/
namespace Eight.Cap
open Finset Masks Checker Rebuild

def degree (m : Mask) (i : Site) : Nat := eight fun j => (edge m i j).toNat
def high (e : Row) := decide (∃ i : Site, 5 < degree e.2 i)
def removed := Rim.pending.filter high
def pending := Rim.pending.filter fun e => !high e

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem counts :
    removed.map Prod.fst = [52,72,82,86,95,96,102,121,126,128,154,178] ∧
    pending.length = 105 ∧
    (pending.filter (fun e => degreeSum e == 24)).length = 2 ∧
    (pending.filter (fun e => degreeSum e == 26)).length = 11 ∧
    (pending.filter (fun e => degreeSum e == 28)).length = 35 ∧
    (pending.filter (fun e => degreeSum e == 30)).length = 38 ∧
    (pending.filter (fun e => degreeSum e == 32)).length = 19 := by decide +kernel

noncomputable section
open Matrix FramesCeiling CeilingProof

theorem degree_bound {X : Stationary} (h : X.StrongScreen) {m : Mask}
    (g : Realizes X m) (i : Site) : degree m i ≤ 5 := by
  obtain ⟨σ,c⟩ := g
  have eq (b : Bool) : b.toNat = if b = true then 1 else 0 := by cases b <;> rfl
  have d : degree m i = (univ.filter fun j => X.d (σ i) j = 1).card := by
    rw [degree,eight_eq]
    simp only [eq,c]
    rw [Equiv.sum_comp σ (fun j => if X.d (σ i) j = 1 then 1 else 0 : Site → Nat)]
    simp
  rw [d]
  exact h.degree_cap _

theorem exclude {X : Stationary} (h : X.StrongScreen) (e : Row) (g : high e = true) :
    ¬ Realizes X e.2 := by
  intro r
  obtain ⟨i,l⟩ := of_decide_eq_true g
  exact l.not_ge (degree_bound h r i)

theorem matrix_exclusion (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) (e : Row) (he : e ∈ removed) :
    ¬ ∃ σ : Equiv.Perm Site, ∀ i j, edge e.2 i j = true ↔ minor F (σ i) (σ j) = M ℂ 2 8 := by
  obtain ⟨X,_,eq,h⟩ := strong_structure F hf hm
  rintro ⟨σ,r⟩
  apply exclude h e (List.mem_filter.mp he).2
  refine ⟨σ,?_⟩
  intro i j
  rw [r,← eq]
  have p : 0 < M ℂ 2 8 := opt_pos
  exact ⟨fun k => mul_right_cancel₀ p.ne' (k.trans (one_mul _).symm),fun k => by rw [k,one_mul]⟩

def Tight (X : Stationary) : Prop :=
  (∀ i, (univ.filter fun j => X.d i j = 1).card ≤ 5) ∧
  ∀ σ : Equiv.Perm Site, ∃ i j, 1/5 < |X.d (σ i) (σ j) - StressDual.ideal (j-i)|

theorem residual (bad : (4-Real.sqrt 2)/112 < M ℂ 2 8) :
    ∃ X : Stationary, X.StrongScreen ∧ X.Triconnected ∧ 31250/753 < X.S ∧
      X.S < 32+8*Real.sqrt 2 ∧ ¬ X.HasCycle ∧ Tight X ∧
      (¬ InCatalog X ∨ (Sparse X ∧ ∃ e ∈ pending, Realizes X e.2)) := by
  obtain ⟨X,h,t,l,u,n,a,c⟩ := StressDual.isolated_residual bad
  refine ⟨X,h,t,l,u,n,⟨h.degree_cap,a⟩,?_⟩
  rcases c with no|⟨s,e,he,r⟩
  · exact .inl no
  have lo : high e ≠ true := fun g => exclude h e g r
  exact .inr ⟨s,e,List.mem_filter.mpr ⟨he,by simp [lo]⟩,r⟩

theorem sharp
    (cover : ∀ X : Stationary, X.StrongScreen → X.Triconnected → 31250/753 < X.S →
      X.S < 32+8*Real.sqrt 2 → ¬ X.HasCycle → Tight X → InCatalog X)
    (excludeAll : ∀ X : Stationary, X.StrongScreen → X.Triconnected → 31250/753 < X.S →
      X.S < 32+8*Real.sqrt 2 → ¬ X.HasCycle → Tight X → Sparse X →
      ∀ e ∈ pending, ¬ Realizes X e.2) :
    M ℂ 2 8 = (4-Real.sqrt 2)/112 := by
  refine le_antisymm (le_of_not_gt ?_) global_bounds.1
  intro bad
  obtain ⟨X,h,t,l,u,n,a,c⟩ := residual bad
  obtain ⟨s,e,he,r⟩ := c.resolve_left (not_not.mpr (cover X h t l u n a))
  exact excludeAll X h t l u n a s e he r

end
end Eight.Cap
