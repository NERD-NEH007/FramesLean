import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Real coordinates for the Bloch sphere and finite positive kernels. -/
namespace TwoRow
noncomputable section
open Finset

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ
  unit : x^2 + y^2 + z^2 = 1

def dot (u v : Point) := u.x * v.x + u.y * v.y + u.z * v.z

@[simp] theorem dot_self (u : Point) : dot u u = 1 := by
  simpa [dot, pow_two] using u.unit

theorem dot_ge (u v : Point) : -1 ≤ dot u v := by
  unfold dot
  nlinarith [u.unit, v.unit, sq_nonneg (u.x + v.x),
    sq_nonneg (u.y + v.y), sq_nonneg (u.z + v.z)]

/-- Positivity for all finite signed sums, with no restriction on cardinality. -/
def Pos (K : Point → Point → ℝ) : Prop :=
  ∀ (n : ℕ) (p : Fin n → Point) (w : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, w i * w j * K (p i) (p j)

variable {K L : Point → Point → ℝ}

theorem Pos.rank (f : Point → ℝ) : Pos (fun u v => f u * f v) := by
  intro n p w
  refine (sq_nonneg (∑ i, w i * f (p i))).trans_eq ?_
  symm
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Pos.add (h : Pos K) (g : Pos L) : Pos (fun u v => K u v + L u v) := by
  intro n p w
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_nonneg (h n p w) (g n p w)

theorem Pos.scale (h : Pos K) {a : ℝ} (ha : 0 ≤ a) :
    Pos (fun u v => a * K u v) := by
  intro n p w
  refine (mul_nonneg ha (h n p w)).trans_eq ?_
  symm
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Pos.times (h : Pos K) (f : Point → ℝ) :
    Pos (fun u v => f u * f v * K u v) := by
  intro n p w
  refine (h n p (fun i => w i * f (p i))).trans_eq ?_
  symm
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pos_dot : Pos dot :=
  ((Pos.rank Point.x).add (Pos.rank Point.y)).add (Pos.rank Point.z)

theorem Pos.times_dot (h : Pos K) : Pos (fun u v => dot u v * K u v) := by
  simp only [dot, add_mul]
  exact ((h.times Point.x).add (h.times Point.y)).add (h.times Point.z)

theorem pos_cube : Pos (fun u v => dot u v ^ 3) := by
  have e : (fun u v => dot u v ^ 3) = (fun u v => dot u v * (dot u v * dot u v)) := by
    funext u v
    ring
  rw [e]
  exact pos_dot.times_dot.times_dot

end
end TwoRow
