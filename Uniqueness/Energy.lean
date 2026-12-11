import Uniqueness.Orbit
import FramesTau.TauBound

namespace Uniqueness
open Matrix Frames36 FramesTau

theorem link_lb (G : Frame) (m : ℝ) (hm0 : 0 < m)
    (hm : ∀ t ∈ triples, m ≤ N G t.1 t.2.1 t.2.2) : ∀ k : Fin 6, 24 * m ≤ ∑ a : Fin 6, ∑ b : Fin 6, N G a b k := by
    have hd := ge_of_distinct G m hm
    intro k
    have hcol : ∃ p, G p k ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      have h0 : N G (k.succAbove 0) (k.succAbove 1) k = 0 := by
        simp [N, minor_eq_det3, det3, h]
      have := hd (k.succAbove 0) (k.succAbove 1) k
        (Fin.succAbove_right_injective.ne (by decide)) (Fin.succAbove_ne k 0) (Fin.succAbove_ne k 1)
      linarith
    obtain ⟨p, hp⟩ := hcol
    rw [← link_sum]
    have L := five_point (Matrix.of fun i j : Fin 5 => N G (k.succAbove i) (k.succAbove j) k) m hm0
      (fun i j => by simp only [Matrix.of_apply]; exact N_swap12 G _ _ _)
      (fun i => by simp only [Matrix.of_apply]; exact N_rep12 G _ _)
      (fun i j hij => by
        simp only [Matrix.of_apply]
        exact hd _ _ _ (Fin.succAbove_right_injective.ne hij) (Fin.succAbove_ne k i) (Fin.succAbove_ne k j))
      (link_singular G k p hp)
    simpa only [Matrix.of_apply] using L

theorem equal_energy_of_minor (F : Frame) (hF : F * Fᴴ = 1) (hm : minN F = 1/24) :
    ∀ k, w F k = 1/2 := by
  have hf (t) (ht : t ∈ triples) : 1/24 ≤ N F t.1 t.2.1 t.2.2 := by
    rw [← hm]
    exact Finset.inf'_le _ ht
  have hh (k) : (1:ℝ)/2 ≤ w F k := by
    have h := link_lb F (1/24) (by norm_num) hf k
    rw [vertex_sum F hF k] at h
    linarith
  have hs := w_total F hF
  intro k
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun i => w F i - 1/2)
    (fun i _ => sub_nonneg.mpr (hh i)) (Finset.mem_univ k)
  rw [Finset.sum_sub_distrib, hs] at h
  norm_num at h
  linarith [hh k]
end Uniqueness
