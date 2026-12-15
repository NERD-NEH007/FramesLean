import Eight.TableData

/-! Conditional reduction over the supplied catalog. No completeness assumption
is made about the catalog in the statements that exclude individual graphs. -/
namespace Eight.Masks
noncomputable section
open FramesCeiling CeilingProof Matrix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem verified : eliminated.all verify = true := by decide +kernel

theorem verified_cycles : exceptional.all verifyCycle = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem sizes : eliminated.length = 38 ∧ remaining.length = 137 ∧ exceptional.length = 2 := by
  decide +kernel

def InCatalog (X : Stationary) : Prop :=
  (∃ e ∈ eliminated, Realizes X e.1.2) ∨ (∃ m ∈ exceptional, Realizes X m) ∨
    (∃ e ∈ remaining, Realizes X e.2)

theorem exclude_rows {X : Stationary} (h : X.StrongScreen) :
    ∀ e ∈ eliminated, ¬ Realizes X e.1.2 := by
  intro e he
  exact sound h e (List.all_eq_true.mp verified e he)

theorem reduce {X : Stationary} (h : X.StrongScreen) (noCycle : ¬ X.HasCycle)
    (inside : InCatalog X) : ∃ e ∈ remaining, Realizes X e.2 := by
  rcases inside with ⟨e,he,r⟩|⟨m,hm,r⟩|rest
  · exact (exclude_rows h e he r).elim
  · exact (noCycle (cycle_sound (List.all_eq_true.mp verified_cycles m hm) r)).elim
  · exact rest

theorem matrix_exclusion (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) (e : Entry) (he : e ∈ eliminated) :
    ¬ ∃ σ : Equiv.Perm Site, ∀ i j, edge e.1.2 i j = true ↔ minor F (σ i) (σ j) = M ℂ 2 8 := by
  obtain ⟨X,_,eq,h⟩ := strong_structure F hf hm
  rintro ⟨σ,c⟩
  apply exclude_rows h e he
  refine ⟨σ,?_⟩
  intro i j
  rw [c,← eq]
  have p : 0 < M ℂ 2 8 := opt_pos
  exact ⟨fun t => mul_right_cancel₀ p.ne' (t.trans (one_mul _).symm),fun t => by rw [t,one_mul]⟩

/-- An improving maximum either lies outside the supplied catalog or realizes
one of the 137 unexcluded masks. -/
theorem residual_cases (bad : (4 - Real.sqrt 2)/112 < M ℂ 2 8) :
    ∃ X : Stationary, X.StrongScreen ∧ 31250/753 < X.S ∧ X.S < 32+8*Real.sqrt 2 ∧
      ¬ X.HasCycle ∧ (¬ InCatalog X ∨ ∃ e ∈ remaining, Realizes X e.2) := by
  obtain ⟨X,h,lo,hi,n⟩ := strong_residual bad
  exact ⟨X,h,lo,hi,n,or_iff_not_imp_left.mpr (fun nn => reduce h n (Classical.byContradiction nn))⟩

theorem sharp_of_catalog
    (cover : ∀ X : Stationary, X.StrongScreen → 31250/753 < X.S → X.S < 32+8*Real.sqrt 2 →
      ¬ X.HasCycle → InCatalog X)
    (exclude : ∀ X : Stationary, X.StrongScreen → 31250/753 < X.S → X.S < 32+8*Real.sqrt 2 →
      ¬ X.HasCycle → ∀ e ∈ remaining, ¬ Realizes X e.2) :
    M ℂ 2 8 = (4 - Real.sqrt 2)/112 := by
  apply sharp_of_strong_exclusion
  intro X h lo hi n
  obtain ⟨e,he,r⟩ := reduce h n (cover X h lo hi n)
  exact exclude X h lo hi n e he r

end
end Eight.Masks
