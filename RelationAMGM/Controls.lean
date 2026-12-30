import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import RelationAMGM.Proof

/-!
The four controls: `certified_bound` with one hypothesis removed or reversed is false. Each comes with the value of
`alpha` and of `C = exp (logC ...)` at the counterexample. Last, data that meet every hypothesis with equality.

Relation data of controls 1 to 3: `T = Fin 3`, one relation (`R = Fin 1`) with two terms (`J = Fin 2`), `theta = (1/2, 1/2)`,
`w = 1/3`, `c = 1`, `d = 1`.
-/
namespace RelationAMGMControls
open RelationAMGM

/-- The lone side `x 0`. -/
def lone : Fin 1 → Fin 3 → ℕ := fun _ => ![1, 0, 0]

/-- The terms `x 1` and `x 2`. -/
def terms : Fin 1 → Fin 2 → Fin 3 → ℕ := fun _ => ![![0, 1, 0], ![0, 0, 1]]

/-- The terms `x 1 ^ 2` and `x 2 ^ 2`. -/
def squares : Fin 1 → Fin 2 → Fin 3 → ℕ := fun _ => ![![0, 2, 0], ![0, 0, 2]]

theorem logC_three (l : ℝ) :
    logC (T := Fin 3) (R := Fin 1) (J := fun _ => Fin 2) (fun _ => 1) (fun _ => 1 / 3) (fun _ => l)
      (fun _ _ => 1 / 2) = Real.log 3 + l * Real.log 2 := by
  simp [logC]

theorem const_one : Real.exp (logC (T := Fin 3) (R := Fin 1) (J := fun _ => Fin 2) (fun _ => 1) (fun _ => 1 / 3)
    (fun _ => 1) (fun _ _ => 1 / 2)) = 6 := by
  rw [logC_three, one_mul, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  norm_num

theorem const_third : Real.exp (logC (T := Fin 3) (R := Fin 1) (J := fun _ => Fin 2) (fun _ => 1) (fun _ => 1 / 3)
    (fun _ => 1 / 3) (fun _ _ => 1 / 2)) = 3 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [logC_three, Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos (by norm_num), mul_comm (1 / 3 : ℝ)]

theorem three_lt : (3 : ℝ) < 3 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  have h : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

/-! ### Control 1: `halpha` -/

/-- `alpha = (-2/3, 5/6, 5/6)`. -/
theorem alpha_one : alpha (R := Fin 1) (J := fun _ => Fin 2) 1 (fun _ => 1 / 3) (fun _ => 1) (fun _ _ => 1 / 2)
    lone terms = ![-2 / 3, 5 / 6, 5 / 6] := by
  funext S
  fin_cases S <;> norm_num [alpha, lone, terms, Fin.sum_univ_succ]

/-- `certified_bound` without `halpha` is false: `x = (2, 1, 1)`, `lam = 1`, `H = 4`, `m = 1`, `C = 6`. -/
theorem halpha_needed : ¬ ∀ (x c w : Fin 3 → ℝ) (d : ℕ) (H m : ℝ) (lam : Fin 1 → ℝ) (theta : Fin 1 → Fin 2 → ℝ)
    (ex : Fin 1 → Fin 3 → ℕ) (ey : Fin 1 → Fin 2 → Fin 3 → ℕ)
    (_ : ∀ S, 0 < x S) (_ : ∀ S, 0 ≤ c S) (_ : ∀ S, 0 < w S → 0 < c S)
    (_ : ∀ S, 0 ≤ w S) (_ : ∑ S, w S = 1) (_ : ∑ S, c S * x S ^ d ≤ H)
    (_ : ∀ ρ, 0 ≤ lam ρ) (_ : ∀ ρ j, 0 < theta ρ j) (_ : ∀ ρ, ∑ j, theta ρ j = 1)
    (_ : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x)
    (_ : ∑ S, alpha (J := fun _ => Fin 2) d w lam theta ex ey S = d)
    (_ : 0 < m) (_ : ∀ S, m ≤ x S),
    Real.exp (logC (J := fun _ => Fin 2) c w lam theta) * m ^ d ≤ H := by
  intro h
  have h1 := h ![2, 1, 1] (fun _ => 1) (fun _ => 1 / 3) 1 4 1 (fun _ => 1) (fun _ _ => 1 / 2) lone terms
    (by intro S; fin_cases S <;> norm_num) (fun _ => zero_le_one) (fun _ _ => zero_lt_one)
    (by intro S; norm_num) (by norm_num [Fin.sum_univ_succ]) (by norm_num [Fin.sum_univ_succ])
    (fun _ => zero_le_one) (by intro ρ j; norm_num) (by intro ρ; norm_num [Fin.sum_univ_succ])
    (by intro ρ; norm_num [mono, lone, terms, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (by rw [alpha_one]; norm_num [Fin.sum_univ_succ])
    one_pos (by intro S; fin_cases S <;> norm_num)
  rw [const_one] at h1
  norm_num at h1

/-! ### Control 2: `hsum` -/

/-- `alpha = (0, 2/3, 2/3)`, with sum `4/3`. -/
theorem alpha_two : alpha (R := Fin 1) (J := fun _ => Fin 2) 1 (fun _ => 1 / 3) (fun _ => 1 / 3) (fun _ _ => 1 / 2)
    lone squares = ![0, 2 / 3, 2 / 3] := by
  funext S
  fin_cases S <;> norm_num [alpha, lone, squares, Fin.sum_univ_succ]

/-- `certified_bound` without `hsum` is false: `x 1 ^ 2 + x 2 ^ 2 ≤ x 0`, `x = (1/2, 1/2, 1/2)`, `lam = 1/3`, `H = 3/2`,
`m = 1/2`, `C = 3 * 2 ^ (1/3)`. -/
theorem hsum_needed : ¬ ∀ (x c w : Fin 3 → ℝ) (d : ℕ) (H m : ℝ) (lam : Fin 1 → ℝ) (theta : Fin 1 → Fin 2 → ℝ)
    (ex : Fin 1 → Fin 3 → ℕ) (ey : Fin 1 → Fin 2 → Fin 3 → ℕ)
    (_ : ∀ S, 0 < x S) (_ : ∀ S, 0 ≤ c S) (_ : ∀ S, 0 < w S → 0 < c S)
    (_ : ∀ S, 0 ≤ w S) (_ : ∑ S, w S = 1) (_ : ∑ S, c S * x S ^ d ≤ H)
    (_ : ∀ ρ, 0 ≤ lam ρ) (_ : ∀ ρ j, 0 < theta ρ j) (_ : ∀ ρ, ∑ j, theta ρ j = 1)
    (_ : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x)
    (_ : ∀ S, 0 ≤ alpha (J := fun _ => Fin 2) d w lam theta ex ey S)
    (_ : 0 < m) (_ : ∀ S, m ≤ x S),
    Real.exp (logC (J := fun _ => Fin 2) c w lam theta) * m ^ d ≤ H := by
  intro h
  have h1 := h (fun _ => 1 / 2) (fun _ => 1) (fun _ => 1 / 3) 1 (3 / 2) (1 / 2) (fun _ => 1 / 3) (fun _ _ => 1 / 2)
    lone squares
    (by intro S; norm_num) (fun _ => zero_le_one) (fun _ _ => zero_lt_one)
    (by intro S; norm_num) (by norm_num [Fin.sum_univ_succ]) (by norm_num [Fin.sum_univ_succ])
    (by intro ρ; norm_num) (by intro ρ j; norm_num) (by intro ρ; norm_num [Fin.sum_univ_succ])
    (by intro ρ; norm_num [mono, lone, squares, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (by rw [alpha_two]; intro S; fin_cases S <;> norm_num)
    (by norm_num) (fun _ => le_rfl)
  rw [const_third] at h1
  linarith [three_lt]

/-! ### Control 3: `hrel` reversed -/

/-- `alpha = (0, 1/2, 1/2)`. -/
theorem alpha_three : alpha (R := Fin 1) (J := fun _ => Fin 2) 1 (fun _ => 1 / 3) (fun _ => 1 / 3) (fun _ _ => 1 / 2)
    lone terms = ![0, 1 / 2, 1 / 2] := by
  funext S
  fin_cases S <;> norm_num [alpha, lone, terms, Fin.sum_univ_succ]

/-- `certified_bound` with `hrel` reversed is false: `x = (1, 1, 1)`, `lam = 1/3`, `H = 3`, `m = 1`, `C = 3 * 2 ^ (1/3)`. -/
theorem hrel_direction_needed : ¬ ∀ (x c w : Fin 3 → ℝ) (d : ℕ) (H m : ℝ) (lam : Fin 1 → ℝ)
    (theta : Fin 1 → Fin 2 → ℝ) (ex : Fin 1 → Fin 3 → ℕ) (ey : Fin 1 → Fin 2 → Fin 3 → ℕ)
    (_ : ∀ S, 0 < x S) (_ : ∀ S, 0 ≤ c S) (_ : ∀ S, 0 < w S → 0 < c S)
    (_ : ∀ S, 0 ≤ w S) (_ : ∑ S, w S = 1) (_ : ∑ S, c S * x S ^ d ≤ H)
    (_ : ∀ ρ, 0 ≤ lam ρ) (_ : ∀ ρ j, 0 < theta ρ j) (_ : ∀ ρ, ∑ j, theta ρ j = 1)
    (_ : ∀ ρ, mono (ex ρ) x ≤ ∑ j, mono (ey ρ j) x)
    (_ : ∀ S, 0 ≤ alpha (J := fun _ => Fin 2) d w lam theta ex ey S)
    (_ : ∑ S, alpha (J := fun _ => Fin 2) d w lam theta ex ey S = d)
    (_ : 0 < m) (_ : ∀ S, m ≤ x S),
    Real.exp (logC (J := fun _ => Fin 2) c w lam theta) * m ^ d ≤ H := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 1) (fun _ => 1 / 3) 1 3 1 (fun _ => 1 / 3) (fun _ _ => 1 / 2) lone terms
    (fun _ => one_pos) (fun _ => zero_le_one) (fun _ _ => zero_lt_one)
    (by intro S; norm_num) (by norm_num [Fin.sum_univ_succ]) (by norm_num [Fin.sum_univ_succ])
    (by intro ρ; norm_num) (by intro ρ j; norm_num) (by intro ρ; norm_num [Fin.sum_univ_succ])
    (by intro ρ; norm_num [mono, lone, terms, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (by rw [alpha_three]; intro S; fin_cases S <;> norm_num)
    (by rw [alpha_three]; norm_num [Fin.sum_univ_succ])
    one_pos (fun _ => le_rfl)
  rw [const_third] at h1
  linarith [three_lt]

/-! ### Control 4: `hcw` -/

/-- With no relation, `alpha S = d * w S`. -/
theorem alpha_no_relation {T : Type*} (d : ℕ) (w : T → ℝ) (lam : Fin 0 → ℝ) (theta : Fin 0 → Fin 1 → ℝ)
    (ex : Fin 0 → T → ℕ) (ey : Fin 0 → Fin 1 → T → ℕ) (S : T) :
    alpha (J := fun _ => Fin 1) d w lam theta ex ey S = d * w S := by
  simp [alpha]

theorem const_sqrt_two : Real.exp (logC (T := Fin 2) (R := Fin 0) (J := fun _ => Fin 1) ![1, 0] (fun _ => 1 / 2)
    (fun _ => 0) (fun _ _ => 1)) = √2 := by
  have h : logC (T := Fin 2) (R := Fin 0) (J := fun _ => Fin 1) ![1, 0] (fun _ => 1 / 2)
      (fun _ => 0) (fun _ _ => 1) = Real.log √2 := by
    rw [Real.log_sqrt (by norm_num)]
    simp [logC, Fin.sum_univ_succ]
    ring
  rw [h, Real.exp_log (by positivity)]

/-- `certified_bound` without `hcw` is false: no relation, `w = (1/2, 1/2)`, `c = (1, 0)`, `x = (1, 1)`, `H = 1`, `m = 1`,
`C = √2`. -/
theorem hcw_needed : ¬ ∀ (x c w : Fin 2 → ℝ) (d : ℕ) (H m : ℝ) (lam : Fin 0 → ℝ) (theta : Fin 0 → Fin 1 → ℝ)
    (ex : Fin 0 → Fin 2 → ℕ) (ey : Fin 0 → Fin 1 → Fin 2 → ℕ)
    (_ : ∀ S, 0 < x S) (_ : ∀ S, 0 ≤ c S)
    (_ : ∀ S, 0 ≤ w S) (_ : ∑ S, w S = 1) (_ : ∑ S, c S * x S ^ d ≤ H)
    (_ : ∀ ρ, 0 ≤ lam ρ) (_ : ∀ ρ j, 0 < theta ρ j) (_ : ∀ ρ, ∑ j, theta ρ j = 1)
    (_ : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x)
    (_ : ∀ S, 0 ≤ alpha (J := fun _ => Fin 1) d w lam theta ex ey S)
    (_ : ∑ S, alpha (J := fun _ => Fin 1) d w lam theta ex ey S = d)
    (_ : 0 < m) (_ : ∀ S, m ≤ x S),
    Real.exp (logC (J := fun _ => Fin 1) c w lam theta) * m ^ d ≤ H := by
  intro h
  have h1 := h (fun _ => 1) ![1, 0] (fun _ => 1 / 2) 1 1 1 (fun _ => 0) (fun _ _ => 1) (fun _ _ => 0) (fun _ _ _ => 0)
    (fun _ => one_pos) (by intro S; fin_cases S <;> norm_num)
    (by intro S; norm_num) (by norm_num [Fin.sum_univ_succ]) (by norm_num [Fin.sum_univ_succ])
    (fun ρ => ρ.elim0) (fun ρ => ρ.elim0) (fun ρ => ρ.elim0) (fun ρ => ρ.elim0)
    (by intro S; rw [alpha_no_relation]; norm_num)
    (by simp only [alpha_no_relation]; norm_num [Fin.sum_univ_succ])
    one_pos (fun _ => le_rfl)
  rw [const_sqrt_two] at h1
  have h2 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-! ### The hypotheses can be met, with equality -/

/-- The data of `sharp_example` with `x = (1, 1, 1)`, `H = 3`, `m = 1` meet every hypothesis of `certified_bound`, for every
degree `d`, and the conclusion is an equality. -/
theorem satisfiable (d : ℕ) :
    let x : Fin 3 → ℝ := fun _ => 1
    let c : Fin 3 → ℝ := fun _ => 1
    let w : Fin 3 → ℝ := fun _ => 1 / 3
    let lam : Fin 0 → ℝ := fun _ => 0
    let theta : Fin 0 → Fin 1 → ℝ := fun _ _ => 1
    let ex : Fin 0 → Fin 3 → ℕ := fun _ _ => 0
    let ey : Fin 0 → Fin 1 → Fin 3 → ℕ := fun _ _ _ => 0
    (∀ S, 0 < x S) ∧ (∀ S, 0 ≤ c S) ∧ (∀ S, 0 < w S → 0 < c S) ∧ (∀ S, 0 ≤ w S) ∧ ∑ S, w S = 1 ∧
      ∑ S, c S * x S ^ d ≤ 3 ∧ (∀ ρ, 0 ≤ lam ρ) ∧ (∀ ρ j, 0 < theta ρ j) ∧ (∀ ρ, ∑ j, theta ρ j = 1) ∧
      (∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x) ∧
      (∀ S, 0 ≤ alpha (J := fun _ => Fin 1) d w lam theta ex ey S) ∧
      ∑ S, alpha (J := fun _ => Fin 1) d w lam theta ex ey S = d ∧ (0 : ℝ) < 1 ∧ (∀ S, 1 ≤ x S) ∧
      Real.exp (logC (J := fun _ => Fin 1) c w lam theta) * 1 ^ d = 3 := by
  intro x c w lam theta ex ey
  refine ⟨fun _ => one_pos, fun _ => zero_le_one, fun _ _ => one_pos, fun _ => by norm_num [w], by norm_num [w],
    by norm_num [x, c], fun ρ => ρ.elim0, fun ρ => ρ.elim0, fun ρ => ρ.elim0, fun ρ => ρ.elim0, fun S => ?_, ?_,
    one_pos, fun _ => le_rfl, ?_⟩
  · rw [alpha_no_relation]
    positivity
  · simp only [alpha_no_relation, ← Finset.mul_sum]
    norm_num [w]
  · rw [one_pow, mul_one]
    exact RelationAMGM.Proof.sharp_value

/-- The hypotheses can also be met with equality when a relation is used with a positive multiplier: `x 1 + x 2 ≤ x 0` at
`x = (2, 1, 1)`, `w = (1/2, 1/4, 1/4)`, `lam = 1/2`, `d = 1`, `H = 4`, `m = 1`; then `alpha = (0, 1/2, 1/2)` and `C = 4`. -/
theorem satisfiable_active :
    let x : Fin 3 → ℝ := ![2, 1, 1]
    let c : Fin 3 → ℝ := fun _ => 1
    let w : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let lam : Fin 1 → ℝ := fun _ => 1 / 2
    let theta : Fin 1 → Fin 2 → ℝ := fun _ _ => 1 / 2
    (∀ S, 0 < x S) ∧ (∀ S, 0 ≤ c S) ∧ (∀ S, 0 < w S → 0 < c S) ∧ (∀ S, 0 ≤ w S) ∧ ∑ S, w S = 1 ∧
      ∑ S, c S * x S ^ 1 ≤ 4 ∧ (∀ ρ, 0 ≤ lam ρ) ∧ (∀ ρ j, 0 < theta ρ j) ∧ (∀ ρ, ∑ j, theta ρ j = 1) ∧
      (∀ ρ, ∑ j, mono (terms ρ j) x ≤ mono (lone ρ) x) ∧
      alpha (J := fun _ => Fin 2) 1 w lam theta lone terms = ![0, 1 / 2, 1 / 2] ∧
      ∑ S, alpha (J := fun _ => Fin 2) 1 w lam theta lone terms S = (1 : ℕ) ∧ (0 : ℝ) < 1 ∧ (∀ S, 1 ≤ x S) ∧
      Real.exp (logC (J := fun _ => Fin 2) c w lam theta) * 1 ^ 1 = 4 := by
  intro x c w lam theta
  have ha : alpha (J := fun _ => Fin 2) 1 w lam theta lone terms = ![0, 1 / 2, 1 / 2] := by
    funext S
    fin_cases S <;> norm_num [alpha, lone, terms, w, lam, theta, Fin.sum_univ_succ]
  refine ⟨?_, fun _ => zero_le_one, fun _ _ => one_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ha, ?_, one_pos, ?_, ?_⟩
  · intro S; fin_cases S <;> norm_num [x]
  · intro S; fin_cases S <;> norm_num [w]
  · norm_num [w, Fin.sum_univ_succ]
  · norm_num [x, c, Fin.sum_univ_succ]
  · intro ρ; norm_num [lam]
  · intro ρ j; norm_num [theta]
  · intro ρ; norm_num [theta, Fin.sum_univ_succ]
  · intro ρ; norm_num [x, mono, lone, terms, Fin.sum_univ_succ, Fin.prod_univ_succ]
  · rw [ha]; norm_num [Fin.sum_univ_succ]
  · intro S; fin_cases S <;> norm_num [x]
  · have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h : logC (J := fun _ => Fin 2) c w lam theta = Real.log 4 := by
      simp [logC, c, w, lam, theta, Fin.sum_univ_succ, h4]
      ring
    rw [h, Real.exp_log (by norm_num)]
    norm_num

end RelationAMGMControls
