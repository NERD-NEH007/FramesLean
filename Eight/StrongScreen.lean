import Eight.RowWindow
import Eight.Degree
import Eight.DiamondCut

/-! All analytic screens together, retaining the matrix-to-reading correspondence. -/
namespace Eight
noncomputable section
open Finset Matrix FramesCeiling CeilingProof

namespace Stationary
structure StrongScreen (X : Stationary) : Prop extends X.Screen where
  three : X.Three
  biconnected : X.Biconnected
  window : ∀ i, 176/25 < X.r i ∧ X.r i ≤ X.S - 938/33
  nonuniversal : ∀ i, ∃ k, i ≠ k ∧ 1 < X.d i k
  drawings : ∀ o, ∃ z, X.Drawing o z
  clusters : X.ClusterTest
  no_diamond : ∀ x y a b, ¬ X.Diamond x y a b

theorem nonuniversal {X : Stationary} {i : Site} (h : 176/25 < X.r i) :
    ∃ k, i ≠ k ∧ 1 < X.d i k := by
  by_contra! bad
  have row (k) : X.d i k = 1 - if i = k then 1 else 0 := by
    split
    · subst k; simp [X.diag]
    · rename_i ne
      rw [sub_zero]
      exact le_antisymm (bad k ne) (X.floor _ _ ne)
  have t := X.rows i
  simp only [row,sum_sub_distrib,sum_ite_eq,mem_univ,if_true] at t
  norm_num [Site] at t
  linarith only [t,h]

end Stationary

theorem strong_structure (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) :
    ∃ X : Stationary, X.S = 1 / M ℂ 2 8 ∧
      (∀ i j, X.d i j * M ℂ 2 8 = minor F i j) ∧ X.StrongScreen := by
  obtain ⟨X,s,e,b,t,c⟩ := degree_structure F hf hm
  have eq (i j) : X.d i j * opt = readSq (colsOf F i) (colsOf F j) :=
    (e _ _).trans (read_matrix _ _ _).symm
  have hs : X.S = 1/opt := s
  have cap (i) : X.r i ≤ X.S - 938/33 := by
    have wt : X.r i * opt = weight (colsOf F i) := by
      rw [← X.rows,sum_mul]
      simp only [eq,row_wt F hf]
    have fl : Floor F opt := by unfold opt; rw [← hm]; exact min_le F (by decide)
    apply (mul_le_mul_iff_left₀ opt_pos).mp
    rw [wt,hs,sub_mul,div_mul_cancel₀ _ opt_pos.ne']
    exact quadratic_delete F hf fl i
  have chart := X.chart_exists _ eq
  have lo (i) : 176/25 < X.r i := by
    obtain ⟨z,hz⟩ := chart i
    exact hz.row_lower cap
  have test := cluster_test F hf hm eq
  refine ⟨X,s,e,b,t,c,fun i => ⟨lo i,cap i⟩,fun i => Stationary.nonuniversal (lo i),?_,test,
    fun _ _ _ _ h => h.impossible b.bounds test⟩
  intro i
  obtain ⟨z,hz⟩ := chart i
  exact ⟨z,hz.drawing b.bounds⟩

theorem row_window (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) (i : Site) :
    176/25 * M ℂ 2 8 < ∑ j, minor F i j ∧
      (∑ j, minor F i j) ≤ 1 - 938/33 * M ℂ 2 8 := by
  obtain ⟨X,s,e,h⟩ := strong_structure F hf hm
  have p : 0 < M ℂ 2 8 := opt_pos
  have r := h.window i
  simp only [← e,← sum_mul,X.rows]
  refine ⟨mul_lt_mul_of_pos_right r.1 p,?_⟩
  have u := mul_le_mul_of_nonneg_right r.2 p.le
  rwa [s,sub_mul,div_mul_cancel₀ _ p.ne'] at u

theorem contact_nonuniversal (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) (i : Site) :
    ∃ k, i ≠ k ∧ M ℂ 2 8 < minor F i k := by
  obtain ⟨X,_,e,h⟩ := strong_structure F hf hm
  obtain ⟨k,ik,lt⟩ := h.nonuniversal i
  exact ⟨k,ik,(lt_mul_of_one_lt_left opt_pos lt).trans_eq (e i k)⟩

theorem strong_residual (h : (4 - Real.sqrt 2)/112 < M ℂ 2 8) :
    ∃ X : Stationary, X.StrongScreen ∧ 31250/753 < X.S ∧ X.S < 32 + 8*Real.sqrt 2 ∧ ¬ X.HasCycle := by
  obtain ⟨F,hf,hm⟩ := Strict37.M_attained (by decide : 2 ≤ 8)
  obtain ⟨X,hS,_,hs⟩ := strong_structure F hf hm
  have hp : 0 < M ℂ 2 8 := opt_pos
  have t : X.S < 32 + 8*Real.sqrt 2 := by
    rw [hS,div_lt_iff₀ hp]
    exact inverse_target.symm.trans_lt
      (mul_lt_mul_of_pos_left h (by positivity : 0 < 32 + 8*Real.sqrt 2))
  refine ⟨X,hs,?_,t,fun hh => t.not_ge (X.cycle_sharp hh)⟩
  rw [hS,lt_div_iff₀ hp]
  linarith only [global_bounds.2]

theorem sharp_of_strong_exclusion
    (exclude : ∀ X : Stationary, X.StrongScreen → 31250/753 < X.S →
      X.S < 32 + 8*Real.sqrt 2 → ¬ X.HasCycle → False) :
    M ℂ 2 8 = (4 - Real.sqrt 2)/112 := by
  refine le_antisymm (le_of_not_gt ?_) global_bounds.1
  intro bad
  obtain ⟨X,hs,hl,hu,hn⟩ := strong_residual bad
  exact exclude X hs hl hu hn

end
end Eight
