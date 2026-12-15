import Eight.InputData

/-! Conclusions using the actual squared minors of unrestricted maximizers. -/
namespace Eight.Pivot
noncomputable section
open Masks Checker Matrix FramesCeiling CeilingProof

theorem plan (e : Row) (he : e ∈ Cap.pending) :
    ∃ K : Inputs, K.Nodup ∧ (∀ z ∈ K, z.1 < z.2 ∧ edge e.2 z.1 z.2 = false) ∧
      degreeSum e + 2*K.length = 36 + 2 * excess e ∧ Determines e K := by
  have h : e ∈ Rim.pending := (List.mem_filter.mp he).1
  rw [← bind_rows] at he
  obtain ⟨⟨u,K,L,w,R⟩,m,eq⟩ := List.mem_map.mp he
  change u = e at eq
  subst u
  obtain ⟨c,k,b⟩ := sound _ h (List.all_eq_true.mp checked _ m)
  change clean e.2 K = true at c
  simp only [clean,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at c
  exact ⟨K,c.1,c.2,k,b⟩

def Unique (e : Row) (K : Inputs) : Prop :=
  ∀ F G : Mat 2 8, ∀ σ τ : Equiv.Perm Site, Seed.Fits e F σ → Seed.Fits e G τ →
    (∀ z ∈ K, minor F (σ z.1) (σ z.2) = minor G (τ z.1) (τ z.2)) →
    ∀ i j, minor F (σ i) (σ j) = minor G (τ i) (τ j)

theorem unique_matrix (e : Row) (he : e ∈ Cap.pending) :
    ∃ K : Inputs, K.Nodup ∧ (∀ z ∈ K, z.1 < z.2 ∧ edge e.2 z.1 z.2 = false) ∧
      degreeSum e + 2*K.length = 36 + 2 * excess e ∧ Unique e K := by
  obtain ⟨K,n,c,k,b⟩ := plan e he
  refine ⟨K,n,c,k,?_⟩
  intro F G σ τ f g agree i j
  obtain ⟨P,p,s,w⟩ := f.witness
  obtain ⟨Q,q,t,v⟩ := g.witness
  exact (w.iff v i j).mp (b P Q ⟨p,s⟩ ⟨q,t⟩
    (fun z hz => (w.iff v _ _).mpr (agree z hz)) i j)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem costs : Cap.pending.all (fun e =>
    decide (24 ≤ degreeSum e ∧ degreeSum e ≤ 32 ∧ (degreeSum e = 32 → excess e = 0))) = true := by
  decide +kernel

theorem two_readings (e : Row) (he : e ∈ Cap.pending) (h : degreeSum e = 32) :
    ∃ K : Inputs, K.length = 2 ∧ K.Nodup ∧
      (∀ z ∈ K, z.1 < z.2 ∧ edge e.2 z.1 z.2 = false) ∧ Unique e K := by
  have a := (of_decide_eq_true (List.all_eq_true.mp costs e he)).2.2 h
  obtain ⟨K,n,c,k,b⟩ := unique_matrix e he
  exact ⟨K,by omega,n,c,b⟩

theorem strict_inputs (bad : (4-Real.sqrt 2)/112 < M ℂ 2 8)
    (F : Mat 2 8) (hf : F * Fᴴ = 1) (hm : minDet F (by decide) = M ℂ 2 8) :
    ∃ e ∈ Cap.pending, ∃ σ : Equiv.Perm Site, Seed.Fits e F σ ∧
      ∃ K : Inputs, 2 ≤ K.length ∧ K.length ≤ 7 ∧ K.Nodup ∧
        (∀ z ∈ K, z.1 < z.2 ∧ edge e.2 z.1 z.2 = false) ∧ Unique e K := by
  obtain ⟨e,he,σ,r⟩ := Census.matrix_residual bad F hf hm
  obtain ⟨lo,hi,_⟩ := of_decide_eq_true (List.all_eq_true.mp costs e he)
  have le : excess e ≤ 1 := by unfold excess; split <;> decide
  obtain ⟨K,n,c,k,b⟩ := unique_matrix e he
  exact ⟨e,he,σ,r,K,by omega,by omega,n,c,b⟩

theorem contact_count (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) :
    (∑ i, ∑ j, if minor F i j = M ℂ 2 8 then 1 else 0 : ℕ) ∈
      ({24,26,28,30,32} : Finset ℕ) := by
  obtain ⟨e,he,σ,r⟩ := Census.classification F hf hm
  have c : degreeSum e ∈ ({24,26,28,30,32} : Finset ℕ) := by
    rcases List.mem_cons.mp he with rfl|mem
    · decide +kernel
    obtain ⟨lo,hi,_⟩ := of_decide_eq_true (List.all_eq_true.mp costs e mem)
    obtain ⟨K,_,_,k,_⟩ := plan e mem
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have f (b : Bool) : b.toNat = if b = true then 1 else 0 := by cases b <;> rfl
  rw [← Equiv.sum_comp σ (fun i => ∑ j, if minor F i j = M ℂ 2 8 then 1 else 0 : Site → ℕ)]
  have d (i : Site) : (∑ j, if minor F (σ i) j = M ℂ 2 8 then 1 else 0 : ℕ) =
      ∑ j, (edge e.2 i j).toNat := by
    rw [← Equiv.sum_comp σ (fun j => if minor F (σ i) j = M ℂ 2 8 then 1 else 0 : Site → ℕ)]
    simp only [f,r]
  simp only [d]
  simpa only [degreeSum,eight_eq] using c

end
end Eight.Pivot
