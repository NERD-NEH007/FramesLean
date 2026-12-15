import Eight.Hinge

/-! Exposed edges give the required sign across the plane of a two-contact site. -/
namespace Eight.Stationary
noncomputable section

variable (X : Stationary)
def gapAt (x y z : Site) := X.r x * X.d y z + X.r y * X.d x z - X.r z

namespace TwoContacts
variable {X} {i a b : Site} (h : X.TwoContacts i a b)
include h

theorem project_gap (x y z : Site) :
    X.d a b * X.axis i a b z * X.gapAt x y i +
    X.wing i a b z * X.gapAt x y a + X.wing i b a z * X.gapAt x y b =
    X.ht i a b z * (X.r x * X.ht i a b y + X.r y * X.ht i a b x) +
      2 * X.d a b * X.gapAt x y z := by
  unfold gapAt
  rw [X.ds y z,X.ds x z]
  linear_combination - X.r x * h.mixed_hinge z y - X.r y * h.mixed_hinge z x - h.row_project z

theorem cross (bounds : X.RowBounds) (w x y : Site)
    (px : 0 < X.ht i a b w * X.ht i a b x)
    (ny : X.ht i a b w * X.ht i a b y ≤ 0) (p : 0 < X.a x y) :
    X.ht i a b w * X.ht i a b x * X.axis i a b y -
    X.axis i a b x * (X.ht i a b w * X.ht i a b y) ≤ 0 := by
  obtain ⟨zi,za,zb⟩ := h.zero_base
  have nx := (mul_ne_zero_iff.mp px.ne').2
  have xi : x ≠ i := by rintro rfl; contradiction
  have xa : x ≠ a := by rintro rfl; contradiction
  have xb : x ≠ b := by rintro rfl; contradiction
  have xy := X.contact _ _ p.ne'
  have yi : y ≠ i := by
    intro eq
    have e := h.only x ((X.ds i x).trans (by rw [← eq]; exact xy))
    exact e.elim xa xb
  by_cases ya : y = a
  · subst y
    simp [axis,za,X.ds a i,h.ia,X.diag]
  by_cases yb : y = b
  · subst y
    simp [axis,zb,X.ds b i,h.ib,X.diag,X.ds b a]
  have gp (z : Site) (xz : x ≠ z) (yz : y ≠ z) : 0 < X.gapAt x y z :=
    sub_pos.mpr (bounds.edge_gap xy xz yz)
  have gx : X.gapAt x y x = 0 := by simp [gapAt,X.diag,X.ds y x,xy]
  have gy : X.gapAt x y y = 0 := by simp [gapAt,X.diag,xy]
  have ex := h.project_gap x y x
  have ey := h.project_gap x y y
  rw [gx] at ex
  rw [gy] at ey
  obtain ⟨lx,rx⟩ := h.wings bounds xi xa xb
  obtain ⟨ly,ry⟩ := h.wings bounds yi ya yb
  have dp : 0 < X.d a b := by linarith only [X.floor _ _ h.ab]
  apply (mul_le_mul_iff_right₀ (mul_pos dp (gp i xi yi))).mp
  have cut := congrArg (fun t => X.ht i a b w * X.ht i a b x * t) ey
  have cut' := congrArg (fun t => X.ht i a b w * X.ht i a b y * t) ex
  linarith only [cut,cut',
    mul_pos px (mul_pos ly (gp a xa ya)), mul_pos px (mul_pos ry (gp b xb yb)),
    mul_nonpos_of_nonpos_of_nonneg ny (mul_pos lx (gp a xa ya)).le,
    mul_nonpos_of_nonpos_of_nonneg ny (mul_pos rx (gp b xb yb)).le]

/-- First-order obstruction. Every two-contact site has strictly negative
curvature coefficient delta - 1, including when all signed heights vanish. -/
theorem delta_lt (bounds : X.RowBounds) : X.delta i < 1 := by
  by_contra! hd
  obtain ⟨w,hw⟩ := h.nonflat bounds hd
  have q := (h.signed_field w).no_positive h.axis_field (by linarith only [hd])
    (h.cross bounds w) w
  exact q.not_gt (mul_self_pos.mpr hw)

end TwoContacts
end
end Eight.Stationary
