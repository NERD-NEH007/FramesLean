import Eight.Level8
import Eight.LeafData
import Eight.Exceptional

/-! Complete coverage for every screened triconnected stationary system.
No planarity hypothesis or external enumeration theorem is used. -/
namespace Eight.Census
open Masks Checker

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem bind_leaves : leaves.map Prod.fst = level8 := by decide +kernel

theorem last_level {X : Stationary} (s : X.StrongScreen) : Front X 8 level8 :=
  stage8 s (stage7 s (stage6 s (stage5 s (stage4 s (stage3 s (stage2 s (stage1 s (start X))))))))

theorem complete {X : Stationary} (s : X.StrongScreen) (t : X.Triconnected) : Covered X := by
  obtain ⟨g,m,p⟩ := last_level s
  rw [← bind_leaves] at m
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
  exact leaf_sound s t r p (List.all_eq_true.mp passed _ hr)

theorem catalog {X : Stationary} (s : X.StrongScreen) (t : X.Triconnected) : InCatalog X :=
  catalog_of_covered (complete s t)

theorem ordinary {X : Stationary} (s : X.StrongScreen) (t : X.Triconnected)
    (n : ¬ X.HasCycle) : Sparse X ∧ ∃ e ∈ Cap.pending, Realizes X e.2 := by
  rcases complete s t with ⟨e,he,r⟩|⟨m,hm,r⟩
  · have a : e ∈ Rim.pending := (List.mem_filter.mp he).1
    exact ⟨sparse_of_row (List.mem_filter.mp a).1 r,e,he,r⟩
  exact (n (cycle_sound (List.all_eq_true.mp verified_cycles _ hm) r)).elim

noncomputable section
open Matrix FramesCeiling CeilingProof

theorem classification (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) :
    ∃ e ∈ rows, ∃ σ : Equiv.Perm Site, ∀ i j,
      edge e.2 i j = true ↔ minor F (σ i) (σ j) = M ℂ 2 8 := by
  obtain ⟨X,_,eq,s,t⟩ := triple_structure F hf hm
  exact matrix_of_covered (complete s t) hf hm eq

theorem residual (bad : (4-Real.sqrt 2)/112 < M ℂ 2 8) :
    ∃ X : Stationary, X.StrongScreen ∧ X.Triconnected ∧ 31250/753 < X.S ∧
      X.S < 32+8*Real.sqrt 2 ∧ ¬ X.HasCycle ∧ Cap.Tight X ∧
      Sparse X ∧ ∃ e ∈ Cap.pending, Realizes X e.2 := by
  obtain ⟨X,h,t,l,u,n,a,_⟩ := Cap.residual bad
  exact ⟨X,h,t,l,u,n,a,ordinary h t n⟩

theorem sharp
    (excludeAll : ∀ X : Stationary, X.StrongScreen → X.Triconnected → 31250/753 < X.S →
      X.S < 32+8*Real.sqrt 2 → ¬ X.HasCycle → Cap.Tight X → Sparse X →
      ∀ e ∈ Cap.pending, ¬ Realizes X e.2) :
    M ℂ 2 8 = (4-Real.sqrt 2)/112 :=
  Cap.sharp (fun _ s t _ _ _ _ => catalog s t) excludeAll

theorem matrix_residual (bad : (4-Real.sqrt 2)/112 < M ℂ 2 8)
    (F : Mat 2 8) (hf : F * Fᴴ = 1) (hm : minDet F (by decide) = M ℂ 2 8) :
    ∃ e ∈ Cap.pending, ∃ σ : Equiv.Perm Site, Seed.Fits e F σ := by
  obtain ⟨e,he,σ,r⟩ := classification F hf hm
  rcases List.mem_cons.mp he with rfl|h
  · have c := pattern_of_exceptional (F := F) (m := anti) (by decide) σ r
    exact (bad.ne (global_iff.mpr ⟨F,hf,hm,_,c⟩).symm).elim
  exact ⟨e,h,σ,hf,hm,r⟩

theorem sharp_matrix
    (bound : ∀ e ∈ Cap.pending, ∀ F : Mat 2 8, ∀ σ : Equiv.Perm Site, Seed.Fits e F σ →
      minDet F (by decide) ≤ (4-Real.sqrt 2)/112) :
    M ℂ 2 8 = (4-Real.sqrt 2)/112 := by
  refine le_antisymm (le_of_not_gt ?_) global_bounds.1
  intro bad
  obtain ⟨F,hf,hm⟩ := Strict37.M_attained (by decide : 2 ≤ 8)
  obtain ⟨e,he,σ,r⟩ := matrix_residual bad F hf hm
  exact bad.not_ge (hm.ge.trans (bound e he F σ r))

end
end Eight.Census
