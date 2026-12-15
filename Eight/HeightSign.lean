import Eight.Triangles

/-! Strict separation of every contact triangle from every exterior site. -/
namespace Eight.Stationary
noncomputable section
open Finset

structure RowBounds (X : Stationary) : Prop where
  cap : ∀ i, X.r i < 15
  edge : ∀ i j, X.d i j = 1 → 15 < X.r i + X.r j

theorem RowBounds.edge_gap {X : Stationary} (h : X.RowBounds) {i j k : Site}
    (ij : X.d i j = 1) (ik : i ≠ k) (jk : j ≠ k) :
    X.r k < X.r i * X.d j k + X.r j * X.d i k := by
  linarith only [h.cap k,h.edge _ _ ij,mul_le_mul_of_nonneg_left (X.floor _ _ jk)
    (show 0 ≤ X.r i by linarith [X.row_min i]),mul_le_mul_of_nonneg_left (X.floor _ _ ik)
    (show 0 ≤ X.r j by linarith [X.row_min j])]

private theorem triangle_norm {a b c : ℝ}
    (a0 : 7 ≤ a) (b0 : 7 ≤ b) (c0 : 7 ≤ c) (a1 : a < 15) (b1 : b < 15) (c1 : c < 15)
    (h : 25 ≤ a+b+c) : 187 ≤ (a+b+c)^2-2*(a*a+b*b+c*c) := by
  rcases le_total (a+b+c) 31 with hs|hs
  · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs),
      mul_nonneg (sub_nonneg.mpr a0) (sub_nonneg.mpr b0),
      mul_nonneg (sub_nonneg.mpr a0) (sub_nonneg.mpr c0),
      mul_nonneg (sub_nonneg.mpr b0) (sub_nonneg.mpr c0)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ a+b+c-13 by linarith),
      mul_nonneg (sub_nonneg.mpr a0) (sub_nonneg.mpr a1.le),
      mul_nonneg (sub_nonneg.mpr b0) (sub_nonneg.mpr b1.le),
      mul_nonneg (sub_nonneg.mpr c0) (sub_nonneg.mpr c1.le)]

private theorem side_sign {a b c x y z w H t : ℝ} (ha : a < 15) (hb : b < 15) (hc : c < 15)
    (ab : 15 < a+b) (ac : 15 < a+c) (bc : 15 < b+c)
    (hr : 25 ≤ a+b+c) (hw : w < 15) (hh : 13 < H^2)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (sq : t*t = (x+y+z)*(x+y+z)-2*(x*x+y*y+z*z)-2*0)
    (pair : H*t = (a+b+c)*(x+y+z)-2*(a*x+b*y+c*z)-2*w) :
    0 < H*t := by
  by_contra! bad
  have m : a+b+c < 30 := by
    linarith only [bad,pair,hw,
      mul_nonneg (show 0 ≤ b+c-a by linarith) (sub_nonneg.mpr hx),
      mul_nonneg (show 0 ≤ a+c-b by linarith) (sub_nonneg.mpr hy),
      mul_nonneg (show 0 ≤ a+b-c by linarith) (sub_nonneg.mpr hz)]
  have e : x+y+z < 4 := by
    by_contra! big
    linarith only [bad,pair,hw,mul_nonneg (sub_nonneg.mpr m.le) (sub_nonneg.mpr big),
      mul_nonneg (sub_nonneg.mpr bc.le) (sub_nonneg.mpr hx),
      mul_nonneg (sub_nonneg.mpr ac.le) (sub_nonneg.mpr hy),
      mul_nonneg (sub_nonneg.mpr ab.le) (sub_nonneg.mpr hz)]
  have p : 3 ≤ t^2 := by
    linarith only [sq,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz),mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz),
      mul_nonneg (show 0 ≤ x+y+z-3 by linarith) (show 0 ≤ 5-(x+y+z) by linarith)]
  have u : -5 ≤ H*t := by
    linarith only [pair,hw,hr,
      mul_nonneg (show 0 ≤ b+c-a by linarith) (sub_nonneg.mpr hx),
      mul_nonneg (show 0 ≤ a+c-b by linarith) (sub_nonneg.mpr hy),
      mul_nonneg (show 0 ≤ a+b-c by linarith) (sub_nonneg.mpr hz)]
  have q : (13:ℝ)*3 ≤ H^2*t^2 := mul_le_mul hh.le p (by norm_num) (sq_nonneg _)
  rw [← mul_pow] at q
  nlinarith only [q,bad,u]

variable {X : Stationary}
def ht (X : Stationary) (i j k x : Site) := heightAt (X.p i) (X.p j) (X.p k) (X.p x)

theorem mixed_triangle {i j k : Site} (ij : X.d i j = 1) (ik : X.d i k = 1)
    (jk : X.d j k = 1) (x y : Site) :
    X.ht i j k x * X.ht i j k y =
      (X.d x i + X.d x j + X.d x k)*(X.d y i + X.d y j + X.d y k) -
        2*(X.d x i * X.d y i + X.d x j * X.d y j + X.d x k * X.d y k)-2*X.d x y := by
  have hh := triangle_identity ((X.coords i i).trans (X.diag i))
    ((X.coords j j).trans (X.diag j)) ((X.coords k k).trans (X.diag k))
    ((X.coords i j).trans ij) ((X.coords i k).trans ik) ((X.coords j k).trans jk)
    (X.p x) (X.p y)
  simp only [X.coords] at hh
  exact hh

theorem height_row {i j k : Site} (ij : X.d i j = 1) (ik : X.d i k = 1)
    (jk : X.d j k = 1) (x : Site) :
    (∑ y, X.ht i j k y) * X.ht i j k x =
      (X.r i + X.r j + X.r k)*(X.d x i + X.d x j + X.d x k) -
        2*(X.r i * X.d x i + X.r j * X.d x j + X.r k * X.d x k)-2*X.r x := by
  have col (k) : ∑ y, X.d y k = X.r k := by simp only [X.ds _ k,X.rows]
  rw [sum_mul]
  simp only [mixed_triangle ij ik jk,sum_sub_distrib,← mul_sum,← sum_mul,sum_add_distrib,col]

theorem total_height {i j k : Site} (ij : X.d i j = 1) (ik : X.d i k = 1)
    (jk : X.d j k = 1) :
    (∑ y, X.ht i j k y)^2 = (X.r i + X.r j + X.r k)^2 -
        2*(X.r i * X.r i + X.r j * X.r j + X.r k * X.r k)-4*X.S := by
  have col (k) : ∑ y, X.d y k = X.r k := by simp only [X.ds _ k,X.rows]
  rw [pow_two,mul_sum]
  simp only [height_row ij ik jk,sum_sub_distrib,← mul_sum,sum_add_distrib,col,X.total]
  ring

theorem RowBounds.high (h : X.RowBounds) {i j k : Site} (ij : X.d i j = 1)
    (ik : X.d i k = 1) (jk : X.d j k = 1) : 13 < (∑ y, X.ht i j k y)^2 := by
  rw [total_height ij ik jk]
  linarith only [X.upper,triangle_norm (X.row_min i) (X.row_min j) (X.row_min k)
    (h.cap i) (h.cap j) (h.cap k) (X.triangle_rows ij ik jk)]

theorem RowBounds.triangle (h : X.RowBounds) {i j k x : Site} (ij : X.d i j = 1)
    (ik : X.d i k = 1) (jk : X.d j k = 1) (xi : x ≠ i) (xj : x ≠ j) (xk : x ≠ k) :
    0 < (∑ y, X.ht i j k y)*X.ht i j k x := by
  have sq := mixed_triangle ij ik jk x x
  rw [X.diag] at sq
  exact side_sign (h.cap i) (h.cap j) (h.cap k) (h.edge _ _ ij) (h.edge _ _ ik)
    (h.edge _ _ jk) (X.triangle_rows ij ik jk) (h.cap x) (h.high ij ik jk)
    (X.floor _ _ xi) (X.floor _ _ xj) (X.floor _ _ xk) sq (height_row ij ik jk x)

theorem RowBounds.same (h : X.RowBounds) {i j k x y : Site} (ij : X.d i j = 1)
    (ik : X.d i k = 1) (jk : X.d j k = 1) (xi : x ≠ i) (xj : x ≠ j) (xk : x ≠ k)
    (yi : y ≠ i) (yj : y ≠ j) (yk : y ≠ k) : 0 < X.ht i j k x * X.ht i j k y := by
  have p := mul_pos (h.triangle ij ik jk xi xj xk) (h.triangle ij ik jk yi yj yk)
  have e := h.high ij ik jk
  apply (mul_pos_iff_of_pos_left (show 0 < (∑ y, X.ht i j k y)^2 by linarith)).mp
  linarith only [p]

end
end Eight.Stationary
