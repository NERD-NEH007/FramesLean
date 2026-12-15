import FramesCeiling.Objective
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-! Compactness and attainment for all complex Parseval dimensions. -/
namespace Strict37
open Matrix FramesCeiling CeilingProof
noncomputable section

variable {d n : ℕ}

private theorem entry_bound {G : Mat d n} (hG : G * Gᴴ = 1)
    (i : Fin d) (j : Fin n) : ‖G i j‖ ≤ 1 := by
  have h := congrArg (fun M : Mat d d => (M i i).re) hG
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] at h
  have hj := Finset.single_le_sum (f := fun k => Complex.normSq (G i k))
    (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
  rw [h, Complex.normSq_eq_norm_sq] at hj
  nlinarith [norm_nonneg (G i j)]

theorem compact_parseval (d n : ℕ) : IsCompact {G : Mat d n | G * Gᴴ = 1} := by
  let box : Set (Fin n → ℂ) := {v | ∀ j, v j ∈ Metric.closedBall (0 : ℂ) 1}
  have hb : IsCompact box :=
    isCompact_pi_infinite (s := fun _ : Fin n => Metric.closedBall (0 : ℂ) 1)
      (fun _ => isCompact_closedBall _ _)
  have all : IsCompact {G : Mat d n | ∀ i, G i ∈ box} :=
    isCompact_pi_infinite (s := fun _ : Fin d => box) (fun _ => hb)
  have hc : Continuous (fun G : Mat d n => G * Gᴴ) :=
    continuous_id.matrix_mul continuous_id.matrix_conjTranspose
  apply all.of_isClosed_subset (isClosed_eq hc continuous_const)
  intro G hg i j
  rw [Metric.mem_closedBall,dist_zero_right]
  exact entry_bound hg i j

theorem continuous_minDet (hd : d ≤ n) :
    Continuous (fun G : Mat d n => minDet G hd) := by
  classical
  let _ := Fintype.ofFinite (Fin d ↪o Fin n)
  let f := fun (c : Fin d ↪o Fin n) (G : Mat d n) => ‖(G.submatrix id c).det‖^2
  apply Continuous.finset_inf'_apply (f := f)
    (s := Finset.univ) ⟨Fin.castLEOrderEmb hd,Finset.mem_univ _⟩
  intro c _
  have hc : Continuous (fun G : Mat d n => G) := continuous_id
  exact (hc.matrix_submatrix id c).matrix_det.norm.pow 2

theorem M_attained (hd : d ≤ n) : ∃ G : Mat d n, G * Gᴴ = 1 ∧ minDet G hd = M ℂ d n := by
  have hne : {G : Mat d n | G * Gᴴ = 1}.Nonempty :=
    ⟨_,coordinate_parseval (𝕂 := ℂ) hd⟩
  obtain ⟨G,hg,hm⟩ := (compact_parseval d n).exists_isMaxOn hne (continuous_minDet hd).continuousOn
  refine ⟨G,hg,le_antisymm ?_ ?_⟩
  · exact le_csSup (floors_bddAbove d n hd) ⟨G,hg,min_le G hd⟩
  · apply csSup_le (floors_nonempty ℂ d n hd)
    rintro t ⟨H,hH,ht⟩
    exact (le_min H hd t ht).trans (hm hH)

end
end Strict37
