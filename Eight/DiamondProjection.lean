import Eight.Diamond

namespace Eight.Stationary.Diamond
noncomputable section
open Finset

variable {X : Stationary} {x y a b : Site} (h : X.Diamond x y a b)
include h

theorem mixed_pair (k l : Site) :
    X.d a b * (4-X.d a b) * (X.offset x y k * X.offset x y l) =
      X.d a b * X.pairAxis x y a b k * (X.d l x + X.d l y) +
      2 * X.pairWing x y a b k * X.d l a + 2 * X.pairWing x y b a k * X.d l b -
      2 * X.d a b * (4-X.d a b) * X.d k l := by
  have p := h.reverse.pairWing_eq k
  have q := h.reverse.pairWing_eq l
  have t := congrArg₂ (· * ·) p q
  rw [mul_mul_mul_comm,mixed_triangle h.xy h.xa h.ya,mixed_triangle h.xy h.xa h.ya,
    X.ds b x,X.ds b y,h.xb,h.yb,X.diag] at t
  unfold pairWing at t
  rw [X.ds b a] at t
  unfold offset pairAxis pairWing
  rw [X.ds b a]
  linarith only [t]

theorem row_pair (bounds : X.RowBounds) (k : Site) :
    X.d a b * X.pairAxis x y a b k * (X.r x + X.r y) +
      2 * X.pairWing x y a b k * X.r a + 2 * X.pairWing x y b a k * X.r b =
      2 * X.d a b * (4-X.d a b) * X.r k := by
  have col (j) : ∑ l, X.d l j = X.r j := by simp only [X.ds _ j,X.rows]
  have z : ∑ l, X.offset x y l = 0 := by
    simp only [offset,sum_sub_distrib,col,h.equal_rows bounds,sub_self]
  have e := sum_congr (s₁ := univ) rfl fun l _ => h.mixed_pair k l
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,z,col,X.rows,mul_zero] at e
  linarith only [e]

theorem gap_pair (bounds : X.RowBounds) (i j k : Site) :
    X.d a b * X.pairAxis x y a b k * (X.gapAt i j x + X.gapAt i j y) +
    2 * X.pairWing x y a b k * X.gapAt i j a + 2 * X.pairWing x y b a k * X.gapAt i j b =
    X.d a b * (4-X.d a b) * X.offset x y k * (X.r i * X.offset x y j + X.r j * X.offset x y i) +
    2 * X.d a b * (4-X.d a b) * X.gapAt i j k := by
  unfold gapAt
  rw [X.ds j k,X.ds i k]
  linear_combination -X.r i * h.mixed_pair k j - X.r j * h.mixed_pair k i - h.row_pair bounds k

theorem flat_negative (bounds : X.RowBounds) {k : Site}
    (kx : k ≠ x) (ky : k ≠ y) (ka : k ≠ a) (kb : k ≠ b)
    (z : X.offset x y k = 0) : X.pairAxis x y a b k < 0 := by
  have e := h.mixed_pair k k
  rw [z,X.diag] at e
  by_contra! bad
  have p := h.wing_pos bounds kx ky kb
  have q := h.reverse.wing_pos bounds kx ky ka
  linarith only [e,mul_pos p (X.pos_d ka),mul_pos q (X.pos_d kb),
    mul_nonneg (mul_nonneg (X.pos_d h.ab).le bad) (add_pos (X.pos_d kx) (X.pos_d ky)).le]

theorem cross (bounds : X.RowBounds) (w i j : Site)
    (ix : i ≠ x) (iy : i ≠ y)
    (pi : 0 < X.offset x y w * X.offset x y i)
    (p : 0 < X.a i j) :
    j ≠ x ∧ j ≠ y ∧ (X.offset x y w * X.offset x y j ≤ 0 →
      X.offset x y w * X.offset x y i * X.pairAxis x y a b j -
      X.pairAxis x y a b i * (X.offset x y w * X.offset x y j) ≤ 0) := by
  have za : X.offset x y a = 0 := by simp [offset,X.ds a x,X.ds a y,h.xa,h.ya]
  have zb : X.offset x y b = 0 := by simp [offset,X.ds b x,X.ds b y,h.xb,h.yb]
  have ni := (mul_ne_zero_iff.mp pi.ne').2
  have ia : i ≠ a := by rintro rfl; contradiction
  have ib : i ≠ b := by rintro rfl; contradiction
  have ij := X.contact _ _ p.ne'
  have jx : j ≠ x := by
    rintro rfl
    exact ((h.onlyX i ((X.ds _ _).trans ij)).resolve_left iy).elim ia ib
  have jy : j ≠ y := by
    rintro rfl
    exact ((h.onlyY i ((X.ds _ _).trans ij)).resolve_left ix).elim ia ib
  refine ⟨jx,jy,?_⟩
  intro nj
  by_cases ja : j = a
  · subst j
    rw [za,show X.pairAxis x y a b a = 0 by
      simp only [pairAxis,X.diag,X.ds a x,X.ds a y,h.xa,h.ya]; ring]
    simp
  by_cases jb : j = b
  · subst j
    rw [zb,show X.pairAxis x y a b b = 0 by
      simp only [pairAxis,X.diag,X.ds b x,X.ds b y,X.ds b a,h.xb,h.yb]; ring]
    simp
  have gp (k : Site) (ik : i ≠ k) (jk : j ≠ k) : 0 < X.gapAt i j k :=
    sub_pos.mpr (bounds.edge_gap ij ik jk)
  have gi : X.gapAt i j i = 0 := by simp [gapAt,X.diag,X.ds j i,ij]
  have gj : X.gapAt i j j = 0 := by simp [gapAt,X.diag,ij]
  have ei := h.gap_pair bounds i j i
  have ej := h.gap_pair bounds i j j
  rw [gi] at ei
  rw [gj] at ej
  have den := mul_pos (X.pos_d h.ab) (add_pos (gp x ix jx) (gp y iy jy))
  apply (mul_le_mul_iff_right₀ den).mp
  have cut := congrArg (fun t => X.offset x y w * X.offset x y i * t) ej
  have cut' := congrArg (fun t => X.offset x y w * X.offset x y j * t) ei
  linarith only [cut,cut',
    mul_pos pi (mul_pos (h.wing_pos bounds jx jy jb) (gp a ia ja)),
    mul_pos pi (mul_pos (h.reverse.wing_pos bounds jx jy ja) (gp b ib jb)),
    mul_nonpos_of_nonpos_of_nonneg nj (mul_pos (h.wing_pos bounds ix iy ib) (gp a ia ja)).le,
    mul_nonpos_of_nonpos_of_nonneg nj (mul_pos (h.reverse.wing_pos bounds ix iy ia) (gp b ib jb)).le]

end
end Eight.Stationary.Diamond
