import Eight.Estimate

/-! The sharp cost inequality for the four opposite pairs. -/
namespace Eight
noncomputable section

structure Table (a b c d u v w z : ℝ) : Prop where
  h0 : Link a b u
  h1 : Link b c v
  h2 : Link c d w
  h3 : Link d a z
  trace : liftCost a b u + liftCost b c v + liftCost c d w + liftCost d a z ≤ u+v+w+z-8
  cross : ((2+a)*(2+c)-(2+b)*(2+d))^2 = (4-u*w)*(4-v*z)
  even : u*w ≤ 4
  odd : v*z ≤ 4

private theorem limit_aux {m A B t : ℝ} (hl : 1 ≤ m) (hh : m ≤ 283/200)
    (ha : 1 ≤ m+A) (ha' : 1 ≤ m-A) (hb : 1 ≤ m+B) (hb' : 1 ≤ m-B)
    (ht : (4*((m+2)*t+A*B))^2 ≤ 1) : -1/8 ≤ t ∧ t ≤ 1/8 := by
  have h1 : A^2 ≤ (m-1)^2 := by nlinarith
  have h2 : B^2 ≤ (m-1)^2 := by nlinarith
  have h3 : (m-1)^2 + 1/4 ≤ (m+2)/8 := by nlinarith
  have h4 : -(1:ℝ) ≤ 4*((m+2)*t+A*B) := by nlinarith only [ht]
  have h5 : 4*((m+2)*t+A*B) ≤ 1 := by nlinarith only [ht]
  have hp : 0 < m+2 := by linarith
  constructor
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [h1,h2,h3,h4,sq_nonneg (A-B)]
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [h1,h2,h3,h5,sq_nonneg (A+B)]

private theorem four_aux {m A B t : ℝ} (hh : m ≤ 283/200)
    (ht : -1/8 ≤ t ∧ t ≤ 1/8) :
    (m+A)^2 + (m+B)^2 + (m-A)^2 + (m-B)^2 ≤ 4*m^2 +
      coeff (m+A)*(t-B)^2 + coeff (m+B)*(A-t)^2 +
      coeff (m-A)*(t+B)^2 + coeff (m-B)*(-A-t)^2 := by
  have e := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 4*t^2+2*A^2+2*B^2 by positivity)
  have f := mul_nonneg (show 0 ≤ 1/8+t by linarith [ht.1]) (sq_nonneg (A+B))
  have g := mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg (A-B))
  unfold coeff
  linarith only [e,f,g,sq_nonneg t,sq_nonneg A,sq_nonneg B]

set_option maxHeartbeats 2200000 in
theorem Table.force {a b c d u v w z : ℝ} (h : Table a b c d u v w z) :
    24 + 2*(a+b+c+d) + (u+v+w+z) ≤ 32 + 8*Real.sqrt 2 →
       a+b+c+d = 4*Real.sqrt 2 ∧ u+v+w+z = 8 := by
  have sum := h.trace
  have cost : 8 ≤ u+v+w+z := by
    linarith only [sum,h.h0.nonneg,h.h1.nonneg,h.h2.nonneg,h.h3.nonneg]
  have H : ((2+a)*(2+c)-(2+b)*(2+d))^2 ≤ 1 := by
    rw [h.cross]
    have hu : 0 ≤ 4-u*w := sub_nonneg.mpr h.even
    have hv : 0 ≤ 4-v*z := sub_nonneg.mpr h.odd
    have hsum : 4-u*w+(4-v*z) ≤ 2 := by
      linarith only [cost,mul_nonneg (sub_nonneg.mpr h.h0.b1) (sub_nonneg.mpr h.h2.b1),
        mul_nonneg (sub_nonneg.mpr h.h1.b1) (sub_nonneg.mpr h.h3.b1)]
    nlinarith only [sq_nonneg ((4-u*w)-(4-v*z)),
      mul_le_mul_of_nonneg_left hsum (add_nonneg hu hv), hsum]
  intro bad
  let m := (a+b+c+d)/4
  let A := (a+b-c-d)/4
  let B := (b+c-d-a)/4
  let t := (a-b+c-d)/4
  have sm : a+b+c+d = 4*m := by unfold m; ring
  have s0 : mid a b = m+A := by unfold mid m A; ring
  have s1 : mid b c = m+B := by unfold mid m B; ring
  have s2 : mid c d = m-A := by unfold mid m A; ring
  have s3 : mid d a = m-B := by unfold mid m B; ring
  have t0 : dif a b = t-B := by unfold dif t B; ring
  have t1 : dif b c = A-t := by unfold dif t A; ring
  have t2 : dif c d = t+B := by unfold dif t B; ring
  have t3 : dif d a = -A-t := by unfold dif t A; ring
  have h0 := h.h0.sum
  have h1 := h.h1.sum
  have h2 := h.h2.sum
  have h3 := h.h3.sum
  rw [s0] at h0
  rw [s1] at h1
  rw [s2] at h2
  rw [s3] at h3
  have hl : 1 ≤ m := by linarith only [h0,h2]
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have rt : 7/5 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 283/200 := by
    constructor <;> nlinarith only [hr,Real.sqrt_nonneg 2]
  have hm : m ≤ Real.sqrt 2 := by linarith only [sm,bad,cost]
  have hh := hm.trans rt.2
  have eq : 4*((m+2)*t + A*B) = (2+a)*(2+c)-(2+b)*(2+d) := by
    unfold m t A B
    ring
  have ht := limit_aux hl hh h0 h2 h1 h3 (t := t) (by rw [eq]; exact H)
  have aux {x : ℝ} (h : -54/100 ≤ x ∧ x ≤ 54/100) : x^2 ≤ 3/10 := by nlinarith [h.1,h.2]
  have a0 := h.h0.estimate (by rw [s0]; linarith only [h2,hh])
    (by rw [t0]; apply aux; constructor <;> linarith only [h1,h3,hh,ht.1,ht.2])
  have a1 := h.h1.estimate (by rw [s1]; linarith only [h3,hh])
    (by rw [t1]; apply aux; constructor <;> linarith only [h0,h2,hh,ht.1,ht.2])
  have a2 := h.h2.estimate (by rw [s2]; linarith only [h0,hh])
    (by rw [t2]; apply aux; constructor <;> linarith only [h1,h3,hh,ht.1,ht.2])
  have a3 := h.h3.estimate (by rw [s3]; linarith only [h1,hh])
    (by rw [t3]; apply aux; constructor <;> linarith only [h0,h2,hh,ht.1,ht.2])
  rw [s0,t0] at a0
  rw [s1,t1] at a1
  rw [s2,t2] at a2
  rw [s3,t3] at a3
  have tot : 8-4*m^2 ≤ 6/5*(u+v+w+z-8) := by
    linarith only [a0,a1,a2,a3,sum,four_aux (A := A) (B := B) hh ht]
  have eqm : m = Real.sqrt 2 := by
    apply le_antisymm hm
    by_contra! contra
    have hrt : 7/5 < Real.sqrt 2 := by nlinarith only [hr,Real.sqrt_nonneg 2]
    have ee := mul_pos (sub_pos.mpr contra)
      (show 0 < Real.sqrt 2 + m - 12/5 by linarith only [hl,hrt])
    linarith only [tot,ee,hr,sm,bad]
  constructor <;> linarith only [sm,bad,cost,eqm]

theorem Table.sharp {a b c d u v w z : ℝ} (h : Table a b c d u v w z) :
    32 + 8*Real.sqrt 2 ≤ 24 + 2*(a+b+c+d) + (u+v+w+z) := by
  by_contra! bad
  obtain ⟨e,f⟩ := h.force bad.le
  linarith only [e,f,bad]

theorem Table.rigid {a b c d u v w z : ℝ} (h : Table a b c d u v w z)
    (hcost : 24 + 2*(a+b+c+d) + (u+v+w+z) ≤ 32 + 8*Real.sqrt 2) :
    a = Real.sqrt 2 ∧ b = Real.sqrt 2 ∧ c = Real.sqrt 2 ∧ d = Real.sqrt 2 ∧
    u = 2 ∧ v = 2 ∧ w = 2 ∧ z = 2 := by
  obtain ⟨sm,sc⟩ := h.force hcost
  have hh := h.trace
  have aux {x y q : ℝ} (k : Link x y q) (he : liftCost x y q = 0) :
      x^2+y^2 = 2*q := by
    exact (div_eq_iff (show q ≠ 0 by linarith only [k.b1])).mp (sub_eq_zero.mp he)
  have n0 := h.h0.nonneg
  have n1 := h.h1.nonneg
  have n2 := h.h2.nonneg
  have n3 := h.h3.nonneg
  have a0 := aux h.h0 (by linarith only [sc,hh,n0,n1,n2,n3])
  have a1 := aux h.h1 (by linarith only [sc,hh,n0,n1,n2,n3])
  have a2 := aux h.h2 (by linarith only [sc,hh,n0,n1,n2,n3])
  have a3 := aux h.h3 (by linarith only [sc,hh,n0,n1,n2,n3])
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have k : (a-Real.sqrt 2)^2+(b-Real.sqrt 2)^2+(c-Real.sqrt 2)^2+(d-Real.sqrt 2)^2 = 0 := by
    linarith only [a0,a1,a2,a3,hr,sc,congrArg (fun x : ℝ => x*Real.sqrt 2) sm]
  have aa : a = Real.sqrt 2 := by nlinarith only [k,sq_nonneg (b-Real.sqrt 2), sq_nonneg (c-Real.sqrt 2),sq_nonneg (d-Real.sqrt 2)]
  subst a
  have bb : b = Real.sqrt 2 := by nlinarith only [k, sq_nonneg (c-Real.sqrt 2),sq_nonneg (d-Real.sqrt 2)]
  subst b
  have cc : c = Real.sqrt 2 := by nlinarith only [k,sq_nonneg (d-Real.sqrt 2)]
  subst c
  have dd : d = Real.sqrt 2 := by linarith only [sm]
  subst d
  exact ⟨rfl,rfl,rfl,rfl,by linarith,by linarith,by linarith,by linarith⟩

end
end Eight
