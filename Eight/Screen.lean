import Eight.Expose
import Eight.Shared
import Eight.EdgeRows
import Eight.Connected

/-! Matrix-level consequences of the graph reduction. -/
namespace Eight
noncomputable section
open Finset Matrix CeilingProof FramesCeiling

namespace Stationary

def HasCycle (X : Stationary) : Prop :=
  ∃ σ : Equiv.Perm Site, ∀ i, X.d (σ i) (σ (i+1)) = 1 ∧ X.d (σ i) (σ (i+2)) = 1

structure Screen (X : Stationary) : Prop where
  bounds : X.RowBounds
  connected : ∀ s : Finset Site, s.Nonempty → sᶜ.Nonempty → ∃ i ∈ s, ∃ j ∉ s, 0 < X.a i j
  min_two : ∀ i, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 0 < X.a i j ∧ 0 < X.a i k
  edges : ∀ i j, X.d i j = 1 → X.Exposed {i,j}
  triangles : ∀ i j k, X.d i j = 1 → X.d i k = 1 → X.d j k = 1 → X.Exposed {i,j,k}
  no_four : ∀ i j k l, X.d i j = 1 → X.d i k = 1 → X.d j k = 1 →
    X.d i l = 1 → X.d j l = 1 → X.d k l = 1 → False
  no_six : ∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ (1 < X.d i k ∨ 1 < X.d j k)
  edge_triangles : ∀ i j k l m, X.d i j = 1 → X.d i k = 1 → X.d j k = 1 →
    X.d i l = 1 → X.d j l = 1 → X.d i m = 1 → X.d j m = 1 → k ≠ l → k ≠ m → l ≠ m → False
  outside_triangle : ∀ i j k, X.d i j = 1 → X.d i k = 1 → X.d j k = 1 →
    ∃ v, v ≠ j ∧ v ≠ k ∧ 0 < X.a i v

theorem cycle_sharp (X : Stationary) (h : X.HasCycle) : 32 + 8*Real.sqrt 2 ≤ X.S := by
  obtain ⟨σ,hh⟩ := h
  let p := fun i => X.p (σ i)
  have z (i) : D (p i) (p i) = 0 := (X.coords _ _).trans (X.diag _)
  have g (i j) (ne : i ≠ j) : 1 ≤ D (p i) (p j) :=
    (X.floor _ _ (σ.injective.ne ne)).trans_eq (X.coords _ _).symm
  have e (i) : D (p i) (p (i+1)) = 1 ∧ D (p i) (p (i+2)) = 1 :=
    ⟨(X.coords _ _).trans (hh i).1,(X.coords _ _).trans (hh i).2⟩
  have t := (ordered_bound p z g e).1
  have row (i) : ∑ j, D (p i) (p j) = X.r (σ i) := by
    simp only [p,X.coords]
    exact (Equiv.sum_comp σ (X.d (σ i))).trans (X.rows _)
  simp only [row] at t
  linarith only [t,Equiv.sum_comp σ X.r,X.total]

end Stationary

theorem maximizer_structure (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) :
    ∃ X : Stationary, X.S = 1 / M ℂ 2 8 ∧
      (∀ i j, X.d i j * M ℂ 2 8 = minor F i j) ∧ X.Screen := by
  obtain ⟨X,hS,hD⟩ := stationary_of_matrix F hf hm
  have eq (i j) : X.d i j * opt = readSq (colsOf F i) (colsOf F j) :=
    (hD _ _).trans (read_matrix _ _ _).symm
  have cap (i) : X.r i < 15 := by
    have ht : X.r i * opt = weight (colsOf F i) := by
      rw [← X.rows,sum_mul]
      simp only [eq,row_wt F hf]
    have fl : Floor F opt := by unfold opt; rw [← hm]; exact min_le F (by decide)
    exact (mul_lt_mul_iff_left₀ opt_pos).mp (ht.trans_lt (row_below F hf fl i))
  have r : X.RowBounds := ⟨cap,fun _ _ edge => phase_rows X (colsOf F) eq edge⟩
  exact ⟨X,hS,hD,r,X.connected,X.neighbors,fun _ _ => r.exposed_pair,fun _ _ _ => r.exposed_triangle,
    fun _ _ _ _ => r.no_clique,no_six_shared X _ r eq,fun _ _ _ _ _ => r.at_most_two,
    fun _ _ _ => r.third⟩

theorem contact_connected (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8)
    (s : Finset Site) (hs : s.Nonempty) (hc : sᶜ.Nonempty) :
    ∃ i ∈ s, ∃ j ∉ s, ‖F 0 i*F 1 j - F 1 i*F 0 j‖^2 = M ℂ 2 8 := by
  obtain ⟨X,_,eq,h⟩ := maximizer_structure F hf hm
  obtain ⟨i,hi,j,hj,hij⟩ := h.connected _ hs hc
  refine ⟨i,hi,j,hj,?_⟩
  change minor F i j = _
  rw [← eq,X.contact _ _ hij.ne',one_mul]

theorem residual (h : (4 - Real.sqrt 2)/112 < M ℂ 2 8) :
    ∃ X : Stationary, X.Screen ∧ 31250/753 < X.S ∧ X.S < 32 + 8*Real.sqrt 2 ∧ ¬ X.HasCycle := by
  obtain ⟨F,hf,hm⟩ := Strict37.M_attained (by decide : 2 ≤ 8)
  obtain ⟨X,hS,_,hs⟩ := maximizer_structure F hf hm
  have hp : 0 < M ℂ 2 8 := opt_pos
  have t : X.S < 32 + 8*Real.sqrt 2 := by
    rw [hS,div_lt_iff₀ hp]
    exact inverse_target.symm.trans_lt
      (mul_lt_mul_of_pos_left h (by positivity : 0 < 32 + 8*Real.sqrt 2))
  refine ⟨X,hs,?_,t,fun hh => t.not_ge (X.cycle_sharp hh)⟩
  rw [hS,lt_div_iff₀ hp]
  linarith only [global_bounds.2]

theorem sharp_of_exclusion
    (exclude : ∀ X : Stationary, X.Screen → 31250/753 < X.S →
      X.S < 32 + 8*Real.sqrt 2 → ¬ X.HasCycle → False) :
    M ℂ 2 8 = (4 - Real.sqrt 2)/112 := by
  refine le_antisymm (le_of_not_gt ?_) global_bounds.1
  intro bad
  obtain ⟨X,hs,hl,hu,hn⟩ := residual bad
  exact exclude X hs hl hu hn

end
end Eight
