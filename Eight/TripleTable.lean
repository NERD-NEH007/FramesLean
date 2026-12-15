import Eight.Triconnected

/-! Seven explicit separators in the previous list. The catalog cover remains an obligation. -/
namespace Eight.Masks
noncomputable section
open Finset Matrix FramesCeiling CeilingProof

def splitId (e : Row) : Bool := [142,143,144,167,172,192,194].contains e.1
def splitRows := remaining.filter splitId
def pendingRows := remaining.filter (fun e => !(splitId e))
def part (e : Row) : Finset Site := if e.1 = 167 ∨ e.1 = 172 then {0,5,6} else {0,2,3}

def cuts (e : Row) : Bool := decide (0 ∈ part e ∧ 1 ∉ part e ∧ 4 ∉ part e ∧ 7 ∉ part e ∧
  ∀ i j : Site, i ∈ part e → j ∉ part e → j ≠ 4 → j ≠ 7 → edge e.2 i j ≠ true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem verified_splits : splitRows.all cuts = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem count_splits :
    splitRows.map Prod.fst = [142,143,144,167,172,192,194] ∧ pendingRows.length = 130 := by
  decide +kernel

theorem split_exclusion {X : Stationary} (h : X.Triconnected) (e : Row) (he : e ∈ splitRows) :
    ¬ Realizes X e.2 := by
  obtain ⟨z,o,f,t,cut⟩ := of_decide_eq_true (List.all_eq_true.mp verified_splits e he)
  rintro ⟨σ,eq⟩
  let U := (part e).map σ.toEmbedding
  have mem (i : Site) : σ i ∈ U ↔ i ∈ part e := by simp [U]
  have ne (i j : Site) (n : i ≠ j) : σ i ≠ σ j := σ.injective.ne n
  have hv : (insert (σ 4) (insert (σ 7) U))ᶜ.Nonempty := by
    refine ⟨σ 1,mem_compl.mpr ?_⟩
    simp only [mem_insert,mem,Equiv.apply_eq_iff_eq]
    simp [o]
  obtain ⟨x,hx,y,hy,k⟩ := h (σ 4) (σ 7) (ne 4 7 (by decide)) U
    ⟨σ 0,(mem _).mpr z⟩ (mt (mem _).mp f) (mt (mem _).mp t) hv
  obtain ⟨i,rfl⟩ := σ.surjective x
  obtain ⟨j,rfl⟩ := σ.surjective y
  simp only [mem_insert,mem,Equiv.apply_eq_iff_eq,not_or] at hy
  exact cut i j ((mem _).mp hx) hy.2.2 hy.1 hy.2.1 ((eq _ _).mpr k)

theorem split_matrix (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) (e : Row) (he : e ∈ splitRows) :
    ¬ ∃ σ : Equiv.Perm Site, ∀ i j, edge e.2 i j = true ↔ minor F (σ i) (σ j) = M ℂ 2 8 := by
  obtain ⟨X,_,eq,_,h⟩ := triple_structure F hf hm
  rintro ⟨σ,c⟩
  apply split_exclusion h e he
  refine ⟨σ,?_⟩
  intro i j
  rw [c,← eq]
  have p : 0 < M ℂ 2 8 := opt_pos
  exact ⟨fun k => mul_right_cancel₀ p.ne' (k.trans (one_mul _).symm),fun k => by rw [k,one_mul]⟩

theorem reduce_triple {X : Stationary} (h : X.StrongScreen) (t : X.Triconnected)
    (n : ¬ X.HasCycle) (c : InCatalog X) : ∃ e ∈ pendingRows, Realizes X e.2 := by
  obtain ⟨e,he,r⟩ := reduce h n c
  have neg : splitId e ≠ true := fun p => split_exclusion t e (List.mem_filter.mpr ⟨he,p⟩) r
  exact ⟨e,List.mem_filter.mpr ⟨he,by simp [neg]⟩,r⟩

theorem triple_residual (bad : (4 - Real.sqrt 2)/112 < M ℂ 2 8) :
    ∃ X : Stationary, X.StrongScreen ∧ X.Triconnected ∧ 31250/753 < X.S ∧
      X.S < 32+8*Real.sqrt 2 ∧ ¬ X.HasCycle ∧
      (¬ InCatalog X ∨ ∃ e ∈ pendingRows, Realizes X e.2) := by
  obtain ⟨F,hf,hm⟩ := Strict37.M_attained (by decide : 2 ≤ 8)
  obtain ⟨X,s,_,h,t⟩ := triple_structure F hf hm
  have hp : 0 < M ℂ 2 8 := opt_pos
  have upper : X.S < 32 + 8*Real.sqrt 2 := by
    rw [s,div_lt_iff₀ hp]
    exact inverse_target.symm.trans_lt
      (mul_lt_mul_of_pos_left bad (by positivity : 0 < 32 + 8*Real.sqrt 2))
  have n : ¬ X.HasCycle := fun q => upper.not_ge (X.cycle_sharp q)
  refine ⟨X,h,t,?_,upper,n,or_iff_not_imp_left.mpr (fun nn =>
    reduce_triple h t n (Classical.byContradiction nn))⟩
  rw [s,lt_div_iff₀ hp]
  linarith only [global_bounds.2]

theorem sharp_of_triples
    (cover : ∀ X : Stationary, X.StrongScreen → X.Triconnected → 31250/753 < X.S →
      X.S < 32+8*Real.sqrt 2 → ¬ X.HasCycle → InCatalog X)
    (exclude : ∀ X : Stationary, X.StrongScreen → X.Triconnected → 31250/753 < X.S →
      X.S < 32+8*Real.sqrt 2 → ¬ X.HasCycle → ∀ e ∈ pendingRows, ¬ Realizes X e.2) :
    M ℂ 2 8 = (4 - Real.sqrt 2)/112 := by
  refine le_antisymm (le_of_not_gt ?_) global_bounds.1
  intro bad
  obtain ⟨X,h,t,l,u,n,c⟩ := triple_residual bad
  obtain ⟨e,he,r⟩ := c.resolve_left (not_not.mpr (cover X h t l u n))
  exact exclude X h t l u n e he r

end
end Eight.Masks
