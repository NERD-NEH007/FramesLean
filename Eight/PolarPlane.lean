import Eight.Table

/-! Planar projected phases. The two ends of a path cut off a strict half-plane
for a third common neighbor, with no trigonometric branch choices. -/
namespace Eight.Polar
noncomputable section

def ip (u v : ℂ) : ℝ := u.re*v.re + u.im*v.im
def cr (u v : ℂ) : ℝ := u.re*v.im - u.im*v.re
theorem comm (u v : ℂ) : ip u v = ip v u := by unfold ip; ring
theorem positive (u : ℂ) : 0 ≤ ip u u := by unfold ip; nlinarith
theorem project (z u v : ℂ) :
    ip z z * ip u v = ip z u * ip z v + cr z u * cr z v := by unfold ip cr; ring

theorem four (x y s t : ℂ) (xx : ip x x = 1) (yy : ip y y = 1)
    (xy : ip x y ≤ 0) (st : ip s t ≤ 0) (xs : ip x s < 0) (ys : ip y s < 0)
    (xt : ip x t < 0) (yt : ip y t < 0) : False := by
  have h : (ip x x * ip y y - ip x y ^ 2) * ip s t =
      ip y y * ip x s * ip x t + ip x x * ip y s * ip y t -
        ip x y * (ip x s * ip y t + ip x t * ip y s) := by
    unfold ip
    ring
  have det : 0 ≤ ip x x * ip y y - ip x y ^ 2 := by
    linarith only [project x y y,sq_nonneg (cr x y)]
  rw [xx,yy] at h det
  linarith only [h,mul_nonpos_of_nonneg_of_nonpos det st,mul_pos_of_neg_of_neg xs xt,
    mul_pos_of_neg_of_neg ys yt,mul_nonpos_of_nonpos_of_nonneg xy
    (add_pos (mul_pos_of_neg_of_neg xs yt) (mul_pos_of_neg_of_neg xt ys)).le]

theorem three (x y s : ℂ) (xx : ip x x = 1) (yy : ip y y = 1) (ss : ip s s = 1)
    {p : ℝ} (xy : 2 * ip x y ≤ 2-p) (xs : 2 * ip x s < 2-p)
    (ys : 2 * ip y s < 2-p) : p < 3 := by
  have h : 0 ≤ ip x x+ip y y+ip s s + 2*(ip x y + ip x s + ip y s) := by
    convert positive (x+y+s) using 1
    simp only [ip,Complex.add_re,Complex.add_im]
    ring
  linarith only [xx,yy,ss,h,xy,xs,ys]

theorem shadow (x y z s : ℂ) (xx : ip x x = 1) (yy : ip y y = 1) (ss : ip s s = 1)
    (xy : ip x y ≤ 1/2) (xs : ip x s < 1/2) (ys : ip y s < 1/2)
    (zz : 0 < ip z z) (eq : ip z y = ip z x) (lt : ip z s < ip z x)
    (sense : 0 < ip z z + 2*ip z x) :
    ip x s + ip y s + ip z s < 0 := by
  have a := project z x x
  have b := project z y y
  have c := project z x y
  have d := project z s s
  have e := project z x s
  have f := project z y s
  rw [xx,mul_one] at a
  rw [yy,mul_one,eq] at b
  rw [eq] at c f
  rw [ss,mul_one] at d
  have turn : cr z y = -cr z x := by
    have ne : cr z y ≠ cr z x := by
      intro r
      rw [r] at c
      linarith only [a,c,mul_le_mul_of_nonneg_left xy zz.le,zz]
    rcases mul_eq_zero.mp (show (cr z y - cr z x)*(cr z y + cr z x) = 0 by
      linarith only [a,b]) with h|h
    · exact (ne (sub_eq_zero.mp h)).elim
    · linarith only [h]
  rw [turn] at c f
  have neg : ip z s < 0 := by
    by_contra! nonneg
    have factor :
        (ip z z*(1/2-ip x s))*(ip z z*(1/2-ip y s)) =
        ip z z * (ip z x * ip z x - 3/4 * ip z z + ip z s*(ip z s-ip z x)) := by
      rw [mul_sub,mul_sub (ip z z) (1/2) (ip y s),e,f]
      linear_combination (cr z s * cr z s) * a + (ip z z - ip z x * ip z x) * d
    have upper : ip z x * ip z x ≤ 3/4 * ip z z := by
      linarith only [a,c,mul_le_mul_of_nonneg_left xy zz.le]
    have bad := mul_nonpos_of_nonneg_of_nonpos zz.le
      (add_nonpos (sub_nonpos.mpr upper)
        (mul_nonpos_of_nonneg_of_nonpos nonneg (sub_nonpos.mpr lt.le)))
    exact (mul_pos (mul_pos zz (sub_pos.mpr xs)) (mul_pos zz (sub_pos.mpr ys))).not_ge
      (factor.trans_le bad)
  apply neg_of_mul_neg_right _ zz.le
  linarith only [e,f,mul_neg_of_pos_of_neg sense neg]

end
end Eight.Polar
