import TwoRow.Kernels
import TwoRow.Bloch
import Mathlib.Tactic.LinearCombination

/-!
A finite polynomial bound for the minimum squared minor in two rows.
The ordered double sum includes the diagonal, which is removed exactly.
-/

namespace TwoRow
noncomputable section
open Matrix CeilingProof FramesCeiling Finset
variable {n : ℕ} {p : Fin n → Point} {w : Fin n → ℝ}

theorem Balanced.energy (h : Balanced p w) :
    ∑ i, ∑ j, w i * w j * dot (p i) (p j) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have e (j : Fin n) : w i * w j * dot (p i) (p j) =
      (w i * (p i).x) * (w j * (p j).x) +
      (w i * (p i).y) * (w j * (p j).y) +
      (w i * (p i).z) * (w j * (p j).z) := by unfold dot; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h.x, h.y, h.z, mul_zero, add_zero]

structure Bound (A : ℝ → ℝ) (a b l : ℝ) : Prop where
  nn : ∀ x : ℝ, -1 ≤ x → 0 ≤ A x
  low : Pos fun u v => A (dot u v) - a
  high : Pos fun u v => b + l * dot u v - (1 - dot u v) * A (dot u v)

theorem Bound.apply {A : ℝ → ℝ} {a b l m : ℝ} (h : Bound A a b l)
    (g : Balanced p w) (hm : 0 ≤ m)
    (hp : ∀ i j, i ≠ j → 2 * m ≤ w i * w j * (1 - dot (p i) (p j))) :
    2 * m * ((n : ℝ) * (n * a) - n * A 1) ≤ 4 * b := by
  let t (i j : Fin n) := dot (p i) (p j)
  have lo : (n : ℝ) * (n * a) ≤ ∑ i, ∑ j, A (t i j) := by
    have hh := h.low n p (fun _ => 1)
    simpa only [t, one_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_nonneg] using hh
  have hi : (∑ i, ∑ j, w i * w j * ((1 - t i j) * A (t i j))) ≤ 4 * b := by
    have hh := h.high n p w
    have e (i j : Fin n) :
        w i * w j * (b + l * t i j - (1 - t i j) * A (t i j)) =
          b * (w i * w j) + l * (w i * w j * t i j) - w i * w j * ((1 - t i j) * A (t i j)) := by ring
    change 0 ≤ ∑ i, ∑ j, w i * w j * (b + l * t i j - (1 - t i j) * A (t i j)) at hh
    have tot : ∑ i, ∑ j, w i * w j = 4 := by
      simp only [← Finset.mul_sum, g.total, ← Finset.sum_mul]
      norm_num
    have z : ∑ i, ∑ j, w i * w j * t i j = 0 := g.energy
    simp only [e, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum] at hh
    have tot' : ∑ i, w i * ∑ j, w j = 4 := by simpa only [← Finset.mul_sum] using tot
    rw [tot', z, mul_zero, add_zero, mul_comm b] at hh
    exact sub_nonneg.mp hh
  have pair (i j : Fin n) :
      2*m * (A (t i j) - if i = j then A 1 else 0) ≤
        w i * w j * ((1 - t i j) * A (t i j)) := by
    by_cases hij : i = j
    · subst j
      simp [t]
    · rw [if_neg hij, sub_zero, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hp i j hij) (h.nn _ (dot_ge _ _))
  calc
    _ ≤ 2 * m * ((∑ i, ∑ j, A (t i j)) - n * A 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [lo]) (by positivity)
    _ = ∑ i, ∑ j, 2*m * (A (t i j) - if i = j then A 1 else 0) := by
      simp only [← Finset.mul_sum, sum_sub_distrib]
      simp [nsmul_eq_mul]
    _ ≤ _ := (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => pair i j))).trans hi

theorem Bound.frame {A : ℝ → ℝ} {a b l m : ℝ} (h : Bound A a b l)
    {F : Mat 2 n} (hf : F * Fᴴ = 1) (hm : 0 ≤ m) (floor : Floor F m) :
    2 * m * ((n : ℝ) * (n * a) - n * A 1) ≤ 4 * b := by
  choose p hp using fun i => sphere_of_column (F 0 i) (F 1 i)
  apply h.apply (balance hp hf) hm
  intro i j hij
  rw [← (hp i).det (hp j)]
  exact mul_le_mul_of_nonneg_left ((floor_iff_pairs F m).mp floor i j hij) (by norm_num)

def linear (t : ℝ) := 1 + t

theorem linear_bound : Bound linear 1 (2/3) 0 := by
  constructor
  · intro x hx
    unfold linear
    linarith
  · simpa [linear] using pos_dot
  · have e : (fun u v => 2/3 + 0 * dot u v - (1 - dot u v) * linear (dot u v)) =
        (fun u v => dot u v ^ 2 - 1/3) := by funext u v; unfold linear; ring
    rw [e]
    exact pos_second

def cubic (c t : ℝ) := (1 + t) * (t + c)^2

theorem cubic_bound {c : ℝ} (hc : 0 ≤ c) (he : c^2 = 1/5) :
    Bound (cubic c) ((8 + 10*c)/15) (4/15) (2*c) := by
  constructor
  · intro x hx
    exact mul_nonneg (by linarith : 0 ≤ 1+x) (sq_nonneg _)
  · have e : (fun u v => cubic c (dot u v) - (8 + 10*c)/15) =
        (fun u v => dot u v ^ 3 + (1 + 2*c) * (dot u v ^ 2 - 1/3) +
          (2*c + 1/5) * dot u v) := by
      funext u v
      unfold cubic
      linear_combination (1 + dot u v) * he
    rw [e]
    exact (pos_cube.add (pos_second.scale (by positivity))).add (pos_dot.scale (by positivity))
  · have e : (fun u v => 4/15 + (2*c) * dot u v - (1 - dot u v) * cubic c (dot u v)) =
        (fun u v => (dot u v ^ 4 - 4/5 * dot u v ^ 2 + 1/15) + 2*c * dot u v ^ 3) := by
      funext u v
      unfold cubic
      linear_combination (dot u v ^ 2 - 1) * he
    rw [e]
    exact pos_fourth.add (pos_cube.scale (by positivity))

theorem six_bound (m : ℝ) (h : FeasibleFloor ℂ 2 6 m) : m ≤ 1/18 := by
  obtain ⟨F,hf,hp⟩ := h
  by_cases hm : 0 ≤ m
  · have k := linear_bound.frame hf hm hp
    norm_num [linear] at k
    linarith
  · linarith

theorem twelve_bound (m : ℝ) (h : FeasibleFloor ℂ 2 12 m) :
    m ≤ (5 - Real.sqrt 5)/360 := by
  obtain ⟨F,hf,hp⟩ := h
  have r := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  by_cases hm : 0 ≤ m
  · have c := cubic_bound (c := Real.sqrt 5 / 5) (by positivity) (by linarith)
    have k := c.frame hf hm hp
    norm_num [cubic] at k
    have hpos : 0 < 48 + 48 * Real.sqrt 5 / 5 := by positivity
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith [congrArg (fun x : ℝ => m * x) r]
  · nlinarith

end
end TwoRow
