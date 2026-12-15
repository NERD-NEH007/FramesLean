import Eight.TwinAxis

/-! Projection in both pole charts. -/
namespace Eight.Twin
noncomputable section
open Polar Stationary
variable {X : Stationary} {i j a b c d u v : Site} {z : Site → ℂ} {r : ℝ}

theorem Core.flip (h : Core X i j a b) : Core X a b i j :=
  ⟨h.ab,h.ij,(X.ds _ _).trans h.ia,(X.ds _ _).trans h.ja,
    (X.ds _ _).trans h.ib,(X.ds _ _).trans h.jb⟩

theorem Core.dot (h : Core X i j a b) (e : End X i j a b u)
    (H : Chart X i j z) :
    ip (z a+z b) (z u) = X.d i u + X.d j u - X.d i j := by
  rw [ip_add]
  have g := ray_at H h.ia h.ja u
  have f := ray_at H h.ib h.jb u
  rw [e.au] at g
  rw [e.bu] at f
  linarith only [g,f]

theorem Core.cross (h : Core X i j a b) (e : End X i j a b u) (f : End X a b i j c)
    (H : Chart X i j z) (cap : X.d i j ≤ 2) (rp : 0 < r) (rs : r^2 = 4-X.d i j*X.d a b)
    (other : X.d a c + X.d b c = X.d a b + r*size X a b c) :
    X.d u c = 1 + size X i j u * size X a b c := by
  obtain ⟨eq,t⟩ := h.align e H cap rp.le rs
  have E := t (z c)
  rw [ip_add,Polar.comm (z u) (z c)] at E
  have l := ray_at H h.ia h.ja c
  have m := ray_at H h.ib h.jb c
  have n := ray_at H f.au f.bu u
  rw [f.au,f.bu] at l m
  rw [X.ds c u] at n
  apply mul_left_cancel₀ (mul_pos rp (X.pos_d h.ij)).ne'
  linear_combination 2*E - size X i j u * (l+m) + r*n + size X i j u * X.d i j * other +
    r*eq + size X i j u * rs

def span (X : Stationary) (i j u v : Site) := size X i j u + size X i j v

theorem Fork.sep (h : Fork X i j a b u v) (H : Chart X i j z)
    (cap : X.d i j ≤ 2) (rp : 0 < r) (rs : r^2 = 4-X.d i j*X.d a b) :
    X.d i j ≤ (size X i j u * size X i j v - 1)^2 := by
  have k := (h.align h.snd H cap rp.le rs).1
  have w := (h.align h.fst H cap rp.le rs).2 (z v)
  rw [h.toCore.dot h.snd H,k] at w
  have dot : ip (z u) (z v) = size X i j u * size X i j v := by
    apply mul_left_cancel₀ rp.ne'
    linear_combination -w
  have m := H u v
  rw [dot,ray,X.ds u j,X.ds u i] at m
  have f := one_le_mul_of_one_le_of_one_le (X.floor _ _ h.fst.iu) (X.floor _ _ h.snd.ju)
  have g := one_le_mul_of_one_le_of_one_le (X.floor _ _ h.fst.ju) (X.floor _ _ h.snd.iu)
  have sq : (size X i j u * size X i j v)^2 = (X.d i u*X.d j v)*(X.d j u*X.d i v) := by
    rw [mul_pow,h.fst.sq,h.snd.sq]
    ring
  rw [sub_sq,sq]
  linarith only [m,mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr g),
    mul_le_mul_of_nonneg_left (X.floor _ _ h.uv) (X.pos_d h.ij).le]

theorem tangent (x y : ℂ) {q : ℝ} (qu : q ≤ 2) (rp : 0 < r)
    (xx : ip x x = r^2) (yy : ip y y ≤ 4-q) :
    -(r*(25/12-q/3)) ≤ ip x y := by
  have e := Polar.project x y y
  rw [xx] at e
  have t : 4-q ≤ (25/12-q/3)^2 := by nlinarith only [sq_nonneg (q-7/4)]
  have cmp := mul_le_mul_of_nonneg_left (yy.trans t) (sq_nonneg r)
  by_contra! bad
  have b : r*(25/12-q/3) < -ip x y := by linarith only [bad]
  have d := mul_self_lt_mul_self
    (mul_nonneg rp.le (by linarith only [qu] : 0 ≤ 25/12-q/3)) b
  linarith only [e,cmp,d,sq_nonneg (cr x y)]

theorem Fork.limit (h : Fork X i j a b u v) (H : Chart X a b z)
    (qu : X.d a b ≤ 2) (rp : 0 < r) (rs : r^2 = 4-X.d i j*X.d a b)
    (l : X.d i u + X.d j u = X.d i j + r*size X i j u)
    (m : X.d i v + X.d j v = X.d i j + r*size X i j v) :
    X.d a b * span X i j u v ≤ 2*(r+(25/12-X.d a b/3)) := by
  have g : ip (z u+z v) (z u+z v) ≤ 4-X.d a b := by
    rw [ip_sum,ray_unit H,ray_unit H,ray_at H h.fst.au h.fst.bu,
      h.fst.au,h.fst.bu,h.snd.au,h.snd.bu]
    linarith only [mul_le_mul_of_nonneg_left (X.floor _ _ h.uv) (X.pos_d h.ab).le]
  have dot := tangent (z i+z j) (z u+z v) qu rp
    (by rw [h.toCore.flip.sum H,rs,mul_comm (X.d a b)]) g
  rw [Polar.comm,ip_add,Polar.comm (z u),Polar.comm (z v),ip_add,ip_add] at dot
  have f (x y : Site) (ax : X.d a x = 1) (bx : X.d b x = 1)
      (ay : X.d a y = 1) (by' : X.d b y = 1) :
      2*ip (z x) (z y) = 2-X.d a b*X.d x y := by
    rw [ray_at H ax bx,ay,by']; ring
  have d := h.toCore.flip
  apply (mul_le_mul_iff_right₀ rp).mp
  unfold span
  linarith only [dot,f i u d.ia d.ja h.fst.au h.fst.bu,f j u d.ib d.jb h.fst.au h.fst.bu,
    f i v d.ia d.ja h.snd.au h.snd.bu,f j v d.ib d.jb h.snd.au h.snd.bu,
    congrArg (fun x => X.d a b*x) l,congrArg (fun x => X.d a b*x) m,rs]

theorem End.extra (e : End X i j a b u) (pl : 1 ≤ X.d i j) (pu : X.d i j ≤ 2)
    (ql : 1 ≤ X.d a b) (qu : X.d a b ≤ 2) (rs : r^2 = 4-X.d i j*X.d a b)
    (l : X.d i u + X.d j u = X.d i j + r*size X i j u) :
    r + leg (X.d i j) (X.d a b) ≤ 2*size X i j u := by
  apply leg_bound pl pu ql qu rs e.low
  linarith only [e.sq,l,mul_nonneg (sub_nonneg.mpr (X.floor _ _ e.iu))
    (sub_nonneg.mpr (X.floor _ _ e.ju))]

theorem Fork.estimate (h : Fork X i j a b u v) (ph : X.Phases)
    (cap : X.d i j ≤ 2) (rp : 0 < r) (rs : r^2 = 4-X.d i j*X.d a b) :
    Estimate (X.d i j) (X.d a b) r (span X i j u v) := by
  obtain ⟨z,H⟩ := ph i j
  obtain ⟨w,W⟩ := ph a b
  have l := (h.align h.fst H cap rp.le rs).1
  have m := (h.align h.snd H cap rp.le rs).1
  have pl := X.floor _ _ h.ij
  have ql := X.floor _ _ h.ab
  have qu := h.cap ph
  refine ⟨pl,cap,line_bound pl cap h.fst.low h.snd.low (h.sep H cap rp rs),?_,
    h.limit W qu rp rs l m⟩
  unfold span
  linarith only [h.fst.extra pl cap ql qu rs l,h.snd.extra pl cap ql qu rs m]

end
end Eight.Twin
