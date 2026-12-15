import Eight.ElevenData

/-! Two families obtained by dropping one link from the four-pair obstruction.
The following reduction makes no assumption that the families can be excluded. -/
namespace Eight.Eleven
open Masks

def shape (middle : Bool) (E : Site → Site → Prop) : Prop :=
  E 0 2 ∧ E 0 3 ∧ E 1 2 ∧ E 2 4 ∧ E 2 5 ∧ E 3 4 ∧ E 3 5 ∧
  E 0 6 ∧ E 1 6 ∧ E 1 7 ∧ (if middle then E 0 7 else E 1 3)

def gap (middle : Bool) : Site × Site := if middle then (1,3) else (0,7)

theorem shape.map {E F : Site → Site → Prop} {b : Bool} (h : shape b E)
    (m : ∀ i j, E i j → F i j) : shape b F := by
  obtain ⟨a,d,c,e,f,g,h,j,k,l,t⟩ := h
  refine ⟨m _ _ a,m _ _ d,m _ _ c,m _ _ e,m _ _ f,m _ _ g,m _ _ h,m _ _ j,m _ _ k,m _ _ l,?_⟩
  cases b
  · exact m 1 3 t
  exact m 0 7 t

theorem shape.full {E : Site → Site → Prop} {b : Bool} (h : shape b E)
    (t : E (gap b).1 (gap b).2) : Twin.Links E := by
  obtain ⟨a,d,c,e,f,g,h,j,k,l,s⟩ := h
  cases b
  · exact ⟨a,d,c,s,e,f,g,h,j,t,k,l⟩
  exact ⟨a,d,c,t,e,f,g,h,j,s,k,l⟩

def record (e : Row) : ℕ × ℕ :=
  ((plans.find? (fun t => t.1 == e.1)).getD (0,0,0)).2

def code (b : Bool) (e : Row) : ℕ := if b then (record e).1 else (record e).2
def flag (b : Bool) (e : Row) := code b e != 0
def tagged (e : Row) := flag true e || flag false e
def family (b : Bool) := Twin.pending.filter (flag b)
def grouped := Twin.pending.filter tagged
def rest := Twin.pending.filter (fun e => !tagged e)

def verify (b : Bool) (e : Row) : Bool :=
  let n := code b e
  let τ := Census.rename n
  decide (∀ i, Census.rename (n >>> 24) (τ i) = i) &&
    @decide (shape b (fun i j => edge e.2 (τ i) (τ j) = true)) (by unfold shape; split <;> infer_instance)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem passed : ∀ b, (family b).all (verify b) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem counts : (family true).length = 23 ∧ (family false).length = 9 ∧
    ((family true).filter (flag false)).length = 5 ∧ grouped.length = 27 ∧
    rest.length = 75 ∧ (rest.filter (fun e => Checker.degreeSum e == 32)).length = 5 := by
  decide +kernel

theorem labeling {b : Bool} {e : Row} (he : e ∈ family b) :
    ∃ τ : Equiv.Perm Site, shape b (fun i j => edge e.2 (τ i) (τ j) = true) := by
  have t := List.all_eq_true.mp (passed b) e he
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at t
  have inj : Function.Injective (Census.rename (code b e)) :=
    Function.LeftInverse.injective (g := Census.rename (code b e >>> 24)) t.1
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj),t.2⟩

theorem split_row {e : Row} (he : e ∈ Twin.pending) : (∃ b, e ∈ family b) ∨ e ∈ rest := by
  by_cases t : tagged e = true
  · left
    rcases Bool.or_eq_true _ _ |>.mp t with h|h
    · exact ⟨true,List.mem_filter.mpr ⟨he,h⟩⟩
    exact ⟨false,List.mem_filter.mpr ⟨he,h⟩⟩
  exact Or.inr (List.mem_filter.mpr ⟨he,by simpa using t⟩)

noncomputable section
open Matrix FramesCeiling CeilingProof

def FamilyAt (b : Bool) (F : Mat 2 8) (σ : Equiv.Perm Site) : Prop :=
  shape b (fun i j => minor F (σ i) (σ j) = M ℂ 2 8) ∧
  M ℂ 2 8 < minor F (σ (gap b).1) (σ (gap b).2)

theorem realize {b : Bool} {e : Row} {F : Mat 2 8} {σ : Equiv.Perm Site}
    (he : e ∈ family b) (f : Seed.Fits e F σ) : ∃ τ : Equiv.Perm Site, FamilyAt b F τ := by
  obtain ⟨ρ,h⟩ := labeling he
  let τ := ρ.trans σ
  have t : shape b (fun i j => minor F (τ i) (τ j) = M ℂ 2 8) :=
    h.map fun i j => (f.2.2 _ _).mp
  have ne : τ (gap b).1 ≠ τ (gap b).2 := τ.injective.ne (by cases b <;> decide)
  have fl : Floor F (M ℂ 2 8) := fun c => f.2.1.ge.trans (min_le F (by decide) c)
  have lb := (TwoRow.floor_iff_pairs _ _).mp fl _ _ ne
  rw [← minor_eq] at lb
  exact ⟨τ,t,lt_of_le_of_ne lb (fun k => Twin.no_links F f.1 f.2.1 τ (t.full k.symm))⟩

theorem reduction (bad : (4-Real.sqrt 2)/112 < M ℂ 2 8)
    (F : Mat 2 8) (hf : F * Fᴴ = 1) (hm : minDet F (by decide) = M ℂ 2 8) :
    (∃ b, ∃ σ : Equiv.Perm Site, FamilyAt b F σ) ∨
    (∃ e ∈ rest, ∃ σ : Equiv.Perm Site, Seed.Fits e F σ) := by
  obtain ⟨e,he,σ,f⟩ := Twin.matrix_residual bad F hf hm
  rcases split_row he with ⟨b,k⟩|k
  · exact .inl ⟨b,realize k f⟩
  exact .inr ⟨e,k,σ,f⟩

theorem sharp
    (groups : ∀ b, ∀ F : Mat 2 8, ∀ σ : Equiv.Perm Site, F * Fᴴ = 1 →
      minDet F (by decide) = M ℂ 2 8 → FamilyAt b F σ →
      minDet F (by decide) ≤ (4-Real.sqrt 2)/112)
    (others : ∀ e ∈ rest, ∀ F : Mat 2 8, ∀ σ : Equiv.Perm Site, Seed.Fits e F σ →
      minDet F (by decide) ≤ (4-Real.sqrt 2)/112) :
    M ℂ 2 8 = (4-Real.sqrt 2)/112 := by
  apply Twin.sharp_matrix
  intro e m F σ f
  rcases split_row m with ⟨b,k⟩|k
  · obtain ⟨τ,h⟩ := realize k f
    exact groups b F τ f.1 f.2.1 h
  exact others e k F σ f

end
end Eight.Eleven
