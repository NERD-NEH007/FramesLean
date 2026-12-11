module
public import Frames37.Fourier
public import Frames37.Triples

/-!
The diagonal and off-diagonal entries of the unscaled Fourier Gram matrix are determined by the two quadratic periods.
-/

@[expose] public section
namespace Frames37
open Matrix

noncomputable def A : ℂ := e 1 + e 2 + e 4
noncomputable def B : ℂ := e 3 + e 5 + e 6
noncomputable def pick (b : Bool) := if b then A else B

theorem period_sum : A + B = -1 := by
  have h := AddChar.sum_mulShift (1 : K) (ZMod.isPrimitive_stdAddChar 7)
  simp only [mul_one, if_neg (by decide +kernel : (1 : K) ≠ 0), Nat.cast_zero] at h
  have hh : ∑ i : Fin 7, e (idx i) = 0 := h
  clear h
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton] at hh
  change e 0 + (e 1 + (e 2 + (e 3 + (e 4 + (e 5 + e 6))))) = 0 at hh
  rw [AddChar.map_zero_eq_one] at hh
  unfold A B
  linear_combination hh

theorem period_prod : A * B = 2 := by
  have h := period_sum
  unfold A B at *
  simp only [add_mul, mul_add, ← AddChar.map_add_eq_mul]
  change ((e 4 + e 5 + e 0) + (e 6 + e 0 + e 2)) + (e 0 + e 1 + e 3) = 2
  rw [AddChar.map_zero_eq_one]
  linear_combination h

theorem gram_difference (x y : Fin 7) : (Dᴴ * D) x y =
    e (idx y-idx x) + e (2*(idx y-idx x)) + e (4*(idx y-idx x)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, D, Complex.star_def, conj_e,
    ← AddChar.map_add_eq_mul, Fin.sum_univ_three]
  have diff (r u v : K) : -(r*u) + r*v = r*(v-u) := by ring
  simp only [diff]
  change e (1*_) + e (2*_) + e (4*_) = _
  rw [one_mul]

private theorem period_table (t : Fin 7) :
    e (idx t) + e (2*idx t) + e (4*idx t) =
    if t = 0 then 3 else pick (res t) := by
  fin_cases t
  · change e 0 + e 0 + e 0 = 3
    rw [AddChar.map_zero_eq_one]; norm_num
  · change e 1 + e 2 + e 4 = e 1 + e 2 + e 4
    ring
  · change e 2 + e 4 + e 1 = e 1 + e 2 + e 4
    ring
  · change e 3 + e 6 + e 5 = e 3 + e 5 + e 6
    ring
  · change e 4 + e 1 + e 2 = e 1 + e 2 + e 4
    ring
  · change e 5 + e 3 + e 6 = e 3 + e 5 + e 6
    ring
  · change e 6 + e 5 + e 3 = e 3 + e 5 + e 6
    ring

theorem gram_diag (x : Fin 7) : (Dᴴ * D) x x = 3 := by
  rw [gram_difference]
  simp
  norm_num

theorem gram_edge {x y : Fin 7} (h : x ≠ y) :
    (Dᴴ * D) x y = pick (res (y - x)) := by
  rw [gram_difference]
  have hd : idx y - idx x = idx (y-x) := rfl
  rw [hd, period_table]
  exact if_neg (sub_ne_zero.mpr h.symm)

theorem gram_reverse {x y : Fin 7} (h : x ≠ y) :
    (Dᴴ * D) y x = pick (!(res (y - x))) := by
  rw [gram_edge h.symm]
  have flip : ∀ u v : Fin 7, u ≠ v → res (u-v) = !(res (v-u)) := by decide +kernel
  rw [flip x y h]

end Frames37
