/-
Bloch-level configurations: weights `a i ≥ 0` and unit directions `u i ∈ S²`.
`rd a u i j = a_i a_j (1 - u_i·u_j)/2` is the squared minor of the corresponding columns,
and `Dval a u = ¼ Σ_{i,j} a_i a_j (1 - u_i·u_j)` is the determinant of `H = Σ g_i g_i^*`
(2 × 2 Cauchy–Binet).
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace Symmetry2n

open Matrix Finset

/-- Vectors of `ℝ³`. -/
abbrev V3 := Fin 3 → ℝ

/-- `x` is a unit vector. -/
def UnitV (x : V3) : Prop := x ⬝ᵥ x = 1

/-- Squared minor of two columns with Bloch data `(a, u)`. -/
noncomputable def rd {n : ℕ} (a : Fin n → ℝ) (u : Fin n → V3) (i j : Fin n) : ℝ :=
  a i * a j * (1 - u i ⬝ᵥ u j) / 2

/-- `det H` for the raw columns with Bloch data `(a, u)`. -/
noncomputable def Dval {n : ℕ} (a : Fin n → ℝ) (u : Fin n → V3) : ℝ :=
  (1 / 4) * ∑ i, ∑ j, a i * a j * (1 - u i ⬝ᵥ u j)

/-- The Bloch-level optimality property: no configuration with all readings `≥ m`
has `det H < 1`. -/
def IsBlochOptimal (n : ℕ) (m : ℝ) : Prop :=
  ∀ (c : Fin n → ℝ) (w : Fin n → V3), (∀ i, 0 ≤ c i) → (∀ i, UnitV (w i)) →
    (∀ i j, i ≠ j → m ≤ rd c w i j) → 1 ≤ Dval c w

lemma dot3 (x y : V3) : x ⬝ᵥ y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [dotProduct, Fin.sum_univ_three]

lemma unitV_iff (x : V3) : UnitV x ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  unfold UnitV; rw [dot3]; constructor <;> intro h <;> nlinarith [h]

lemma rd_symm {n : ℕ} (a : Fin n → ℝ) (u : Fin n → V3) (i j : Fin n) :
    rd a u i j = rd a u j i := by
  unfold rd; rw [dotProduct_comm]; ring

/-- For unit vectors, `u · v ≤ 1`. -/
lemma dot_le_one {x y : V3} (hx : UnitV x) (hy : UnitV y) : x ⬝ᵥ y ≤ 1 := by
  rw [unitV_iff] at hx hy; rw [dot3]
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]

/-- `1 - u · v = ‖u - v‖² / 2` for unit vectors. -/
lemma one_sub_dot {x y : V3} (hx : UnitV x) (hy : UnitV y) :
    1 - x ⬝ᵥ y = ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) / 2 := by
  rw [unitV_iff] at hx hy; rw [dot3]; nlinarith [hx, hy]

/-- Distinct unit vectors have `u · v < 1`. -/
lemma dot_lt_one {x y : V3} (hx : UnitV x) (hy : UnitV y) (hxy : x ≠ y) : x ⬝ᵥ y < 1 := by
  rcases (dot_le_one hx hy).lt_or_eq with h | h
  · exact h
  · exfalso; apply hxy
    have h2 := one_sub_dot hx hy
    rw [h, sub_self] at h2
    have hs : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 = 0 := by linarith
    have q0 := sq_nonneg (x 0 - y 0)
    have q1 := sq_nonneg (x 1 - y 1)
    have q2 := sq_nonneg (x 2 - y 2)
    have e0 : (x 0 - y 0) ^ 2 = 0 := by linarith
    have e1 : (x 1 - y 1) ^ 2 = 0 := by linarith
    have e2 : (x 2 - y 2) ^ 2 = 0 := by linarith
    have h0 : x 0 = y 0 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e0)
    have h1 : x 1 = y 1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e1)
    have h3 : x 2 = y 2 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e2)
    funext k; fin_cases k <;> assumption

lemma rd_nonneg {n : ℕ} {a : Fin n → ℝ} {u : Fin n → V3} (ha : ∀ i, 0 ≤ a i)
    (hu : ∀ i, UnitV (u i)) (i j : Fin n) : 0 ≤ rd a u i j := by
  unfold rd
  have := dot_le_one (hu i) (hu j)
  have := ha i; have := ha j
  have : 0 ≤ a i * a j := mul_nonneg (ha i) (ha j)
  have : 0 ≤ 1 - u i ⬝ᵥ u j := by linarith
  positivity

lemma rd_self {n : ℕ} (a : Fin n → ℝ) {u : Fin n → V3} (hu : ∀ i, UnitV (u i)) (i : Fin n) :
    rd a u i i = 0 := by
  unfold rd; rw [show u i ⬝ᵥ u i = 1 from hu i]; ring

/-- `Dval = ½ Σ_{i,j} rd`. -/
lemma Dval_eq_sum_rd {n : ℕ} (a : Fin n → ℝ) (u : Fin n → V3) :
    Dval a u = (1 / 2) * ∑ i, ∑ j, rd a u i j := by
  unfold Dval rd
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `Dval = ((Σ a)² - ‖Σ a_i u_i‖²)/4`. -/
lemma Dval_eq {n : ℕ} (a : Fin n → ℝ) (u : Fin n → V3) :
    Dval a u = ((∑ i, a i) ^ 2 - (∑ i, a i • u i) ⬝ᵥ (∑ i, a i • u i)) / 4 := by
  unfold Dval
  have h1 : (∑ i, a i) ^ 2 = ∑ i, ∑ j, a i * a j := by
    rw [sq, Finset.sum_mul_sum]
  have h2 : (∑ i, a i • u i) ⬝ᵥ (∑ i, a i • u i) = ∑ i, ∑ j, a i * a j * (u i ⬝ᵥ u j) := by
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `Dval ≤ (Σ a)²/4`. -/
lemma Dval_le {n : ℕ} (a : Fin n → ℝ) (u : Fin n → V3) :
    Dval a u ≤ (∑ i, a i) ^ 2 / 4 := by
  rw [Dval_eq]
  have : 0 ≤ (∑ i, a i • u i) ⬝ᵥ (∑ i, a i • u i) := by
    set v := ∑ i, a i • u i
    rw [dot3]; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  linarith

/-- If two distinct indices have a positive reading then `Dval > 0`. -/
lemma Dval_pos {n : ℕ} {a : Fin n → ℝ} {u : Fin n → V3} (ha : ∀ i, 0 ≤ a i)
    (hu : ∀ i, UnitV (u i)) {i j : Fin n} (hij : 0 < rd a u i j) : 0 < Dval a u := by
  rw [Dval_eq_sum_rd]
  have hnn := rd_nonneg ha hu
  have h1 : rd a u i j ≤ ∑ j', rd a u i j' :=
    Finset.single_le_sum (fun k _ => hnn i k) (Finset.mem_univ j)
  have h2 : ∑ j', rd a u i j' ≤ ∑ i', ∑ j', rd a u i' j' :=
    Finset.single_le_sum (f := fun i' => ∑ j', rd a u i' j')
      (fun k _ => Finset.sum_nonneg fun l _ => hnn k l) (Finset.mem_univ i)
  linarith

end Symmetry2n
