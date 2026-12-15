import TwoRow.Optima
import TwoRow.Antiprism

/-! Two-sided estimates at eight and eleven. The uppers here are polynomial bounds. -/
namespace TwoRow
noncomputable section
open Matrix CeilingProof FramesCeiling

def quad (c t : ℝ) := (t+c)^2

theorem quad_bound {c : ℝ} (hc : 1/2 ≤ c) :
    Bound (quad c) (c^2 + 1/3) (c^2 - (2*c-1)/3) (2*c-c^2) := by
  constructor
  · intro x _
    exact sq_nonneg _
  · have e : (fun u v => quad c (dot u v) - (c^2 + 1/3)) =
        (fun u v => (dot u v ^ 2 - 1/3) + (2*c) * dot u v) := by
      funext u v
      unfold quad
      ring
    rw [e]
    exact pos_second.add (pos_dot.scale (by linarith))
  · have e : (fun u v => c^2 - (2*c-1)/3 + (2*c-c^2) * dot u v -
          (1 - dot u v) * quad c (dot u v)) =
        (fun u v => dot u v ^ 3 + (2*c-1) * (dot u v ^ 2 - 1/3)) := by
      funext u v
      unfold quad
      ring
    rw [e]
    exact pos_cube.add (pos_second.scale (by linarith))

theorem cubic_half : Bound (cubic (1/2)) (11/12) (3/10) 1 := by
  constructor
  · intro x hx
    exact mul_nonneg (by linarith : 0 ≤ 1+x) (sq_nonneg _)
  · have e : (fun u v => cubic (1/2) (dot u v) - 11/12) =
        (fun u v => dot u v ^ 3 + 2 * (dot u v ^ 2 - 1/3) + (5/4) * dot u v) := by
      funext u v
      unfold cubic
      ring
    rw [e]
    exact (pos_cube.add (pos_second.scale (by norm_num))).add (pos_dot.scale (by norm_num))
  · have e : (fun u v => 3/10 + 1 * dot u v - (1 - dot u v) * cubic (1/2) (dot u v)) =
        (fun u v => (dot u v ^ 4 - 4/5 * dot u v ^ 2 + 1/15) +
          dot u v ^ 3 + (1/20) * (dot u v ^ 2 - 1/3)) := by
      funext u v
      unfold cubic
      ring
    rw [e]
    exact (pos_fourth.add pos_cube).add (pos_second.scale (by norm_num))

theorem eight_lower : (4 - Real.sqrt 2)/112 ≤ M ℂ 2 8 :=
  le_csSup (floors_bddAbove 2 8 (by decide)) (feasible_of_witness antiprism)

theorem eight_upper : M ℂ 2 8 ≤ 137/5684 := by
  apply csSup_le (floors_nonempty ℂ 2 8 (by decide))
  intro t h
  obtain ⟨F,hF,hf⟩ := h
  by_cases ht : 0 ≤ t
  · have hb := quad_bound (c := 8/11) (by norm_num)
    have e := hb.frame hF ht hf
    norm_num [quad] at e
    linarith
  · linarith

theorem eleven_upper : M ℂ 2 11 ≤ 36/3685 := by
  apply csSup_le (floors_nonempty ℂ 2 11 (by decide))
  intro t h
  obtain ⟨F,hF,hf⟩ := h
  by_cases ht : 0 ≤ t
  · have e := cubic_half.frame hF ht hf
    norm_num [cubic] at e
    linarith
  · linarith

end
end TwoRow
