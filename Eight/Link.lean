import TwoRow.Sphere
import Mathlib.Tactic.LinearCombination

/-!
The same-side five-column equation. Here x and y are excesses over
the unit floor, while b is the full opposite reading.
-/
namespace Eight
noncomputable section

def height (x : ℝ) := Real.sqrt ((3-x)*(1+x))

def bend (x y : ℝ) := 1 + ((1+x)*(1+y) - height x * height y)/2

structure Link (x y b : ℝ) : Prop where
  x0 : 0 ≤ x
  x3 : x ≤ 3
  y0 : 0 ≤ y
  y3 : y ≤ 3
  b1 : 1 ≤ b
  b4 : b ≤ 4
  eq : b = bend x y

def mid (x y : ℝ) := (x+y)/2
def dif (x y : ℝ) := (x-y)/2
def liftCost (x y b : ℝ) := (x^2+y^2)/b - 2

variable {x y b : ℝ}

theorem height_sq (h : 0 ≤ x) (k : x ≤ 3) : height x ^ 2 = (3-x)*(1+x) :=
  Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))

theorem height_nn (x : ℝ) : 0 ≤ height x := Real.sqrt_nonneg _

theorem Link.sum (h : Link x y b) : 1 ≤ mid x y := by
  have e := h.eq
  unfold bend at e
  have h1 : height x * height y ≤ (1+x)*(1+y) := by linarith [h.b1]
  have h2 : (height x * height y)^2 ≤ ((1+x)*(1+y))^2 :=
    pow_le_pow_left₀ (mul_nonneg (height_nn x) (height_nn y)) h1 2
  rw [mul_pow, height_sq h.x0 h.x3, height_sq h.y0 h.y3] at h2
  have hp : 0 < (1+x)*(1+y) := mul_pos (by linarith [h.x0]) (by linarith [h.y0])
  apply (mul_le_mul_iff_left₀ hp).mp
  unfold mid
  linarith only [h2]

theorem Link.identity (h : Link x y b) :
    (b - mid x y ^ 2)*(3+2*mid x y - dif x y ^ 2 - b) =
      (mid x y-1)^2*dif x y ^ 2 := by
  have e : 2 + (1+x)*(1+y) - 2*b = height x * height y := by
    rw [h.eq, bend]
    ring
  have s := congrArg (fun z : ℝ => z^2) e
  change (2 + (1+x)*(1+y) - 2*b)^2 = (height x * height y)^2 at s
  rw [mul_pow (height x), height_sq h.x0 h.x3, height_sq h.y0 h.y3] at s
  unfold mid dif
  linear_combination -s / 4

theorem Link.side (h : Link x y b) :
    b - mid x y ^ 2 ≤ 3+2*mid x y - dif x y ^ 2 - b := by
  rw [h.eq, bend]
  unfold mid dif
  linarith only [mul_nonneg (height_nn x) (height_nn y)]

theorem Link.bounds (h : Link x y b) :
    mid x y ^ 2 ≤ b ∧ b ≤ mid x y ^ 2 + dif x y ^ 2 := by
  let s := mid x y
  let t := dif x y
  let d := 3+2*s-t^2-b
  have hs : 1 ≤ s := h.sum
  have he : (b-s^2)*d = (s-1)^2*t^2 := h.identity
  have hside : b-s^2 ≤ d := h.side
  have h0 : 0 ≤ d := by
    unfold d
    have h1 : 0 ≤ (3-x)*(3-y) := mul_nonneg (by linarith [h.x3]) (by linarith [h.y3])
    have h2 : 0 ≤ (s-1)*(3-s) := mul_nonneg (by linarith) (by unfold s mid; linarith [h.x3,h.y3])
    unfold s mid at h2
    unfold d s t mid dif at hside
    unfold s t mid dif
    linarith only [h1,h2,hside]
  have hb : s^2 ≤ b := by
    by_contra! hn
    have hzero : d = 0 := by
      by_contra hn'
      have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr hn) (lt_of_le_of_ne h0 (Ne.symm hn'))
      exact hneg.not_ge (he.symm ▸ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [hzero,mul_zero] at he
    rcases mul_eq_zero.mp he.symm with e | e
    · have : s = 1 := by nlinarith
      nlinarith [h.b1]
    · have : t = 0 := by nlinarith
      unfold d at hzero
      nlinarith [h.b4]
  have hs2 : s ≤ 2 := by nlinarith [h.b4]
  have hd : (s-1)^2 ≤ d := by
    have h1 : 0 ≤ (3-x)*(3-y) := mul_nonneg (by linarith [h.x3]) (by linarith [h.y3])
    have h2 : 0 ≤ (s-1)*(2-s) := mul_nonneg (by linarith) (by linarith)
    unfold d s t mid dif at hside ⊢
    unfold s mid at h2
    linarith only [h1,h2,hside]
  refine ⟨hb, ?_⟩
  change b ≤ s^2 + t^2
  rcases h0.eq_or_lt with z | pos
  · linarith only [hside,z,sq_nonneg t]
  · have hk : (b-s^2)*d ≤ t^2*d := by
      rw [he, mul_comm (t^2)]
      exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    linarith only [(mul_le_mul_iff_left₀ pos).mp hk]

theorem Link.nonneg (h : Link x y b) : 0 ≤ liftCost x y b := by
  rw [liftCost, sub_nonneg, le_div_iff₀ (by linarith [h.b1] : 0 < b)]
  have k := h.bounds.2
  unfold mid dif at k
  linarith

end
end Eight
