import Eight.TwinCost
import Eight.PolarTriple

/-! Four common neighbors and the phase direction shared by two exterior sites. -/
namespace Eight.Twin
noncomputable section
open Polar Stationary

variable {X : Stationary} {i j a b c d u v : Site} {z : Site → ℂ}

theorem four_cap (ph : X.Phases) (ij : i ≠ j)
    (ia : X.d i a = 1) (ja : X.d j a = 1) (ib : X.d i b = 1) (jb : X.d j b = 1)
    (ic : X.d i c = 1) (jc : X.d j c = 1) (id' : X.d i d = 1) (jd : X.d j d = 1)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    X.d i j ≤ 2 := by
  by_contra! bad
  obtain ⟨z,h⟩ := ph i j
  have neg {x y} (ix : X.d i x = 1) (jx : X.d j x = 1) (iy : X.d i y = 1)
      (jy : X.d j y = 1) (xy : x ≠ y) : ip (z x) (z y) < 0 := by
    have e := ray_at h ix jx y
    rw [iy,jy] at e
    linarith only [e,bad,mul_le_mul_of_nonneg_left (X.floor _ _ xy) (X.pos_d ij).le]
  exact Polar.four (z a) (z b) (z c) (z d) (by rw [ray_unit h,ia,ja,one_mul])
    (by rw [ray_unit h,ib,jb,one_mul]) (neg ia ja ib jb ab).le (neg ic jc id' jd cd).le
    (neg ia ja ic jc ac) (neg ib jb ic jc bc) (neg ia ja id' jd ad) (neg ib jb id' jd bd)

theorem ip_add (x y t : ℂ) : ip (x+y) t = ip x t + ip y t := by
  simp only [ip,Complex.add_re,Complex.add_im]
  ring

theorem ip_sum (x y : ℂ) : ip (x+y) (x+y) = ip x x + ip y y + 2*ip x y := by
  simp only [ip,Complex.add_re,Complex.add_im]
  ring

theorem axis (x y w : ℂ) {s k : ℝ} (xx : ip x x = 1) (yy : ip y y = 1)
    (xy : ip x y < 1) (ww : ip w w = s^2) (sl : 1 ≤ s)
    (xw : 2*ip x w = k) (yw : 2*ip y w = k) :
    k^2 = ip (x+y) (x+y)*s^2 ∧ ∀ t, s^2*ip (x+y) t = k*ip w t := by
  have wa : ip w x = ip w y := by rw [Polar.comm w x,Polar.comm w y]; linarith only [xw,yw]
  have a := Polar.project w x x
  have b := Polar.project w y y
  have c := Polar.project w x y
  rw [xx,wa] at a
  rw [yy] at b
  rw [wa] at c
  have turn : cr w x + cr w y = 0 := by
    rcases mul_eq_zero.mp (show (cr w x - cr w y)*(cr w x + cr w y) = 0 by
      linarith only [a,b]) with e|e
    · rw [sub_eq_zero.mp e] at c
      linarith only [b,c,mul_lt_mul_of_pos_left xy ((by rw [ww]; exact sq_pos_of_pos (by linarith only [sl])) : 0 < ip w w)]
    exact e
  have cut (t : ℂ) : s^2*ip (x+y) t = k*ip w t := by
    have e := Polar.project w x t
    have f := Polar.project w y t
    rw [ww,Polar.comm w x] at e
    rw [ww,Polar.comm w y] at f
    rw [ip_add]
    linear_combination e + f + cr w t * turn + (ip w t / 2) * xw + (ip w t / 2) * yw
  refine ⟨?_,cut⟩
  have e := cut (x+y)
  rw [Polar.comm w (x+y),ip_add x y w] at e
  linear_combination -e - (k/2)*xw - (k/2)*yw

structure Core (X : Stationary) (i j a b : Site) : Prop where
  ij : i ≠ j
  ab : a ≠ b
  ia : X.d i a = 1
  ib : X.d i b = 1
  ja : X.d j a = 1
  jb : X.d j b = 1

structure End (X : Stationary) (i j a b u : Site) : Prop where
  iu : i ≠ u
  ju : j ≠ u
  au : X.d a u = 1
  bu : X.d b u = 1

structure Fork (X : Stationary) (i j a b u v : Site) : Prop extends Core X i j a b where
  fst : End X i j a b u
  snd : End X i j a b v
  uv : u ≠ v

def size (X : Stationary) (i j u : Site) := Real.sqrt (X.d i u * X.d j u)
def Chart (X : Stationary) (i j : Site) (z : Site → ℂ) : Prop :=
  ∀ x y, 2*ip (z x) (z y) = X.ray i j x y

theorem Fork.cap (h : Fork X i j a b u v) (ph : X.Phases) : X.d a b ≤ 2 := by
  apply four_cap ph h.ab (c := u) (d := v) ((X.ds a i).trans h.ia)
    ((X.ds b i).trans h.ib) ((X.ds a j).trans h.ja) ((X.ds b j).trans h.jb)
    h.fst.au h.fst.bu h.snd.au h.snd.bu h.ij h.fst.iu h.snd.iu h.fst.ju h.snd.ju h.uv

theorem End.sq (e : End X i j a b u) :
    size X i j u ^ 2 = X.d i u * X.d j u :=
  Real.sq_sqrt (mul_pos (X.pos_d e.iu) (X.pos_d e.ju)).le

theorem End.low (e : End X i j a b u) : 1 ≤ size X i j u := by
  nlinarith only [e.sq,Real.sqrt_nonneg (X.d i u * X.d j u),
    one_le_mul_of_one_le_of_one_le (X.floor _ _ e.iu) (X.floor _ _ e.ju),
    show 0 ≤ size X i j u from Real.sqrt_nonneg _]

theorem Core.sum (h : Core X i j a b) (H : Chart X i j z) :
    ip (z a+z b) (z a+z b) = 4-X.d i j*X.d a b := by
  rw [ip_sum,ray_unit H,ray_unit H,ray_at H h.ia h.ja,h.ia,h.ib,h.ja,h.jb]
  ring

theorem Core.align (h : Core X i j a b) (e : End X i j a b u) (H : Chart X i j z)
    (cap : X.d i j ≤ 2) {r : ℝ} (rl : 0 ≤ r) (rs : r^2 = 4-X.d i j*X.d a b) :
    X.d i u + X.d j u = X.d i j + r*size X i j u ∧
    ∀ t, size X i j u * ip (z a+z b) t = r*ip (z u) t := by
  have less : ip (z a) (z b) < 1 := by
    have f := ray_at H h.ia h.ja b
    rw [h.ib,h.jb] at f
    linarith only [f,mul_pos (X.pos_d h.ij) (X.pos_d h.ab)]
  obtain ⟨sq,t⟩ := axis (z a) (z b) (z u) (k := X.d i u + X.d j u - X.d i j)
    (by rw [ray_unit H,h.ia,h.ja,one_mul]) (by rw [ray_unit H,h.ib,h.jb,one_mul])
    less ((ray_unit H u).trans e.sq.symm) e.low
    (by rw [ray_at H h.ia h.ja,e.au,mul_one]) (by rw [ray_at H h.ib h.jb,e.bu,mul_one])
  rw [h.sum H,← rs,← mul_pow] at sq
  have l : 0 < size X i j u := by linarith only [e.low]
  have eq := (sq_eq_sq₀ (by linarith only [cap,X.floor _ _ e.iu,X.floor _ _ e.ju])
    (mul_nonneg rl l.le)).mp sq
  refine ⟨by linarith only [eq],fun w => ?_⟩
  have c := t w
  rw [eq] at c
  apply mul_left_cancel₀ l.ne'
  linear_combination c

end
end Eight.Twin
