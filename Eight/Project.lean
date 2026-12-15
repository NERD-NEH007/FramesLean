import Eight.Variation

/-! Rank-one test directions for the contact multipliers. -/
namespace Eight
noncomputable section
open Finset Matrix TwoRow CeilingProof

def proj (u v : Col) : Col := (wedge u v * star v.2, -(wedge u v * star v.1))

theorem flow_proj (u v : Col) : flow u (proj u v) = readSq u v := by
  simp only [readSq,proj,wedge,flow,rp,Complex.star_def,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.conj_re,Complex.conj_im]
  ring

set_option maxHeartbeats 1400000 in
theorem kick_proj (u v z : Col) :
    2 * kick u (proj u z) v =
    weight z * readSq u v + weight v * readSq u z - weight u * readSq v z := by
  simp only [kick,readSq,weight,wt,proj,wedge,rp,Complex.star_def,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem flow_self (u : Col) : flow u u = weight u := by
  simp [flow,rp,weight,wt,Complex.normSq_apply]

theorem kick_self (u v : Col) : kick u u v = readSq u v := by
  simp [kick,rp,readSq,Complex.normSq_apply]

theorem weight_nn (u : Col) : 0 ≤ weight u := wt_nonneg _ _

theorem read_le (u v : Col) : readSq u v ≤ weight u * weight v := by
  have he : weight u * weight v - readSq u v =
      Complex.normSq (u.1*star v.1 + u.2*star v.2) := by
    simp only [readSq,weight,wt,wedge,Complex.star_def,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.conj_re,Complex.conj_im]
    ring
  apply sub_nonneg.mp
  rw [he]
  exact Complex.normSq_nonneg _

theorem row_wt (F : Mat 2 8) (hf : F * Fᴴ = 1) (i : Site) :
    ∑ j, readSq (colsOf F i) (colsOf F j) = weight (colsOf F i) := by
  let w := fun i => weight (colsOf F i)
  choose p hp using fun i => sphere_of_column (F 0 i) (F 1 i)
  have hb : Balanced p w := balance hp hf
  have e (j) : 2 * readSq (colsOf F i) (colsOf F j) =
      w i * w j - w i * (w j * dot (p i) (p j)) := by
    change 2 * detSq (F 0 i) (F 1 i) (F 0 j) (F 1 j) = _
    rw [(hp i).det (hp j)]
    unfold w weight colsOf
    ring
  have h : 2 * (∑ j, readSq (colsOf F i) (colsOf F j)) = w i*2 := by
    rw [mul_sum]
    simp only [e,sum_sub_distrib,← mul_sum,hb.total,hb.at_site,mul_zero,sub_zero]
  change _ = w i
  linarith

end
end Eight
