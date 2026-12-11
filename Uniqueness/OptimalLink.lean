import Uniqueness.Energy
import Uniqueness.LinkMatching

namespace Uniqueness
open Matrix Frames36 FramesTau

/-- Positive excesses at any vertex of an optimizer form a matching in its five-site link. -/
theorem optimizer_links (F : Frame) (hF : F*Fᴴ=1) (hm : minN F=1/24) (k : Fin 6) :
    ∀ i j l : Fin 5, j≠l → ¬(1/24 < N F (k.succAbove i) (k.succAbove j) k ∧
      1/24 < N F (k.succAbove i) (k.succAbove l) k) := by
  let D := Matrix.of fun i j : Fin 5 => N F (k.succAbove i) (k.succAbove j) k
  have hf (t) (ht : t ∈ triples) : 1/24 ≤ N F t.1 t.2.1 t.2.2 := by
    rw [← hm]
    exact Finset.inf'_le _ ht
  have hd := ge_of_distinct F _ hf
  have hcol : ∃ p, F p k≠0 := by
    by_contra! h
    have hv := equal_energy_of_minor F hF hm k
    simp [w,h] at hv
  obtain ⟨p,hp⟩ := hcol
  have he : ∑ i, ∑ j, D i j = 24*(1/24:ℝ) := by
    change (∑ i : Fin 5, ∑ j : Fin 5, N F (k.succAbove i) (k.succAbove j) k) = _
    rw [link_sum,vertex_sum F hF,equal_energy_of_minor F hF hm]
    norm_num
  exact five_point_matching D (1/24) (by norm_num)
    (fun i j => N_swap12 F _ _ _) (fun i => N_rep12 F _ _)
    (fun i j hij => hd _ _ _ (Fin.succAbove_right_injective.ne hij) (Fin.succAbove_ne k i) (Fin.succAbove_ne k j))
    (link_singular F k p hp) he
end Uniqueness
