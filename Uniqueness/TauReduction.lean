import Uniqueness.SpectralEquality
import Frames36.Release

namespace Uniqueness
open Matrix Frames36 FramesTau
private theorem complement (t : Fin 6 × Fin 6 × Fin 6) (ht : t ∈ triples) :
    ∃ u ∈ triples, ∀ f : Fin 6 → ℝ,
      f t.1 + f t.2.1 + f t.2.2 + (f u.1 + f u.2.1 + f u.2.2) = ∑ j, f j := by
  rcases mem_triples_cases t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨(3, 4, 5), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(2, 4, 5), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(2, 3, 5), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(2, 3, 4), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(1, 4, 5), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(1, 3, 5), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(1, 3, 4), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(1, 2, 5), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(1, 2, 4), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(1, 2, 3), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(0, 4, 5), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(0, 3, 5), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(0, 3, 4), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(0, 2, 5), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(0, 2, 4), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(0, 2, 3), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(0, 1, 5), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(0, 1, 4), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(0, 1, 3), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring
  · refine ⟨(0, 1, 2), by decide +kernel, fun f => ?_⟩
    simp only [Fin.sum_univ_six]; ring

theorem triple_floor (F : Frame) (hF : F * Fᴴ = 1) (h : TauFloor F)
    (t) (ht : t ∈ triples) :
    1/12 * (w F t.1 + w F t.2.1 + w F t.2.2 - 1) ≤ N F t.1 t.2.1 t.2.2 := by
  obtain ⟨u,hu,hs⟩ := complement t ht
  apply minor_of_closed_box F
  · exact fun v _ => h t ht v
  · intro v _
    have he := hs (fun j => Complex.normSq (∑ r, star (F r j) * v r))
    change qf F t.1 t.2.1 t.2.2 v + qf F u.1 u.2.1 u.2.2 v = _ at he
    rw [full_sum F hF v] at he
    linarith [h u hu v]

theorem minor_optimal_of_tau_and_equal_energy (F : Frame) (hF : F * Fᴴ = 1)
    (h : TauFloor F) (hw : ∀ k, w F k = 1/2) : minN F = 1/24 := by
  apply le_antisymm (Frames36.Release.MC36.1 F hF)
  apply Finset.le_inf'
  intro t ht
  have he := triple_floor F hF h t ht
  rw [hw, hw, hw] at he
  linarith
end Uniqueness
