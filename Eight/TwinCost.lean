import Eight.ThreeAnchor

/-! Real inequalities for two overlapping pairs with four common contacts each. -/
namespace Eight.Twin
noncomputable section

def line (p : ℝ) := 127/100 + 14/100*p
def leg (p q : ℝ) := (585/1000+414/1000*p)*(2048/1000-318/1000*q)

variable {p q r s t U V : ℝ}

theorem line_bound (pl : 1 ≤ p) (pu : p ≤ 2) (sl : 1 ≤ s) (tl : 1 ≤ t)
    (sep : p ≤ (s*t-1)^2) : 2*line p ≤ s+t := by
  have e : 1 + 41/100*(p-1) ≤ s*t-1 := by
    have m : 1 ≤ s*t := one_le_mul_of_one_le_of_one_le sl tl
    by_contra! bad
    linarith only [sep,mul_self_lt_mul_self (by linarith only [m] : 0 ≤ s*t-1) bad,
      mul_nonneg (sub_nonneg.mpr pl) (sub_nonneg.mpr pu),pl]
  by_contra! bad
  have b := mul_self_lt_mul_self (by linarith only [sl,tl] : 0 ≤ s+t) bad
  unfold line at b
  linarith only [b,e,sq_nonneg (s-t),mul_nonneg (sub_nonneg.mpr pl) (sub_nonneg.mpr pu),pl,pu]

theorem leg_bound (pl : 1 ≤ p) (pu : p ≤ 2) (ql : 1 ≤ q) (qu : q ≤ 2)
    (rs : r^2 = 4-p*q) (sl : 1 ≤ s) (k : p+r*s ≤ 1+s^2) :
    r + leg p q ≤ 2*s := by
  have ep : (585/1000+414/1000*p)^2 ≤ p := by
    linarith only [mul_nonneg (sub_nonneg.mpr pl) (sub_nonneg.mpr pu),pl,pu]
  have eq : (2048/1000-318/1000*q)^2 ≤ 4-q := by
    linarith only [mul_nonneg (sub_nonneg.mpr ql) (sub_nonneg.mpr qu),ql,qu]
  have e : (leg p q)^2 ≤ p*(4-q) := by
    rw [leg,mul_pow]
    exact mul_le_mul ep eq (sq_nonneg _) (by linarith only [pl])
  have b : r ≤ 2 := by nlinarith only [rs,one_le_mul_of_one_le_of_one_le pl ql]
  by_contra! bad
  have h : 2*s-r < leg p q := by linarith only [bad]
  linarith only [pow_lt_pow_left₀ h (by linarith only [b,sl]) (by decide : 2 ≠ 0),k,rs,e]

structure Estimate (p q r U : ℝ) : Prop where
  pl : 1 ≤ p
  pu : p ≤ 2
  base : 2*line p ≤ U
  extra : r + leg p q ≤ U
  limit : q*U ≤ 2*(r+(25/12-q/3))

theorem envelope (a : Estimate p q r U) (b : Estimate q p r V)
    (rl : 0 ≤ r) (rs : r^2 = 4-p*q) :
    130/3 ≤ 18+3*(p+q)+r*(U+V)+U*V := by
  let w := p+q
  have l : 2 ≤ w := by unfold w; linarith only [a.pl,b.pl]
  have e : 4-w^2/4 ≤ r^2 := by unfold w; linarith only [rs,sq_nonneg (p-q)]
  have u := a.base
  have v := b.base
  unfold line at u v
  have ul : 282/100 ≤ U := by linarith only [u,a.pl]
  have vl : 282/100 ≤ V := by linarith only [v,b.pl]
  have low : 508/100 + 28/100*w ≤ U+V := by unfold w; linarith only [u,v]
  have reduce : 130/3 ≤ 18+3*w+(r+282/100)*(U+V)-(282/100)^2 →
      130/3 ≤ 18+3*(p+q)+r*(U+V)+U*V := by
    intro h
    unfold w at h
    linarith only [h,mul_nonneg (sub_nonneg.mpr ul) (sub_nonneg.mpr vl)]
  apply reduce
  rcases le_total w (27/8) with h|h
  · have m := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)
    have rt : 269/100-48/100*w ≤ r := by
      by_contra! bad
      linarith only [mul_self_lt_mul_self rl bad,e,m,l,h]
    have ex : 2*r+289/100+28/100*w ≤ U+V := by
      have i := a.extra
      have j := b.extra
      unfold leg at i j
      unfold w at l h m ⊢
      linarith only [i,j,m,l,h,sq_nonneg (p-q)]
    have z : 827/100-68/100*w ≤ U+V := by linarith only [rt,ex]
    have f := mul_le_mul (add_le_add_left rt (282/100)) z (by linarith only [h])
      (by linarith only [rl])
    linarith only [f,sq_nonneg (w-27/8),h]
  rcases le_total w (171/50) with g|g
  · have rt : 376/100-80/100*w ≤ r := by
      by_contra! bad
      linarith only [mul_self_lt_mul_self rl bad,e,
        mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g),h,g]
    have f := mul_le_mul (add_le_add_left rt (282/100)) low (by linarith only [l])
      (by linarith only [rl])
    linarith only [f,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g),h,g]
  have rt : 104/100 ≤ r := by
    unfold w at g
    linarith only [g,a.limit,b.limit,mul_le_mul_of_nonneg_left u (by linarith only [b.pl] : 0 ≤ q),
      mul_le_mul_of_nonneg_left v (by linarith only [a.pl] : 0 ≤ p),
      mul_nonneg (sub_nonneg.mpr a.pu) (sub_nonneg.mpr b.pu)]
  linarith only [g,low,mul_nonneg (sub_nonneg.mpr rt) (by linarith only [ul,vl] : 0 ≤ U+V)]

end
end Eight.Twin
