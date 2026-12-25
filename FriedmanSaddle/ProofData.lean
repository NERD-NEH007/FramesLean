import FriedmanSaddle.Statement
import FriedmanSaddle.ProofCalculus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
The data at `A0`: the minors along a line, the first and second derivatives, and the values along `W` and `J`.
-/
namespace FriedmanSaddle.Work
open Matrix Filter Topology

theorem sum20 (f : Fin 20 → ℝ) : ∑ k, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 +
    f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 := by
  simp only [Fin.sum_univ_castSucc, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  rfl

theorem sum9 (f : Fin 9 → ℝ) : ∑ k, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_castSucc, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  rfl

theorem tri_enum_pf : (∀ k, StrictMono (tri k)) ∧ Function.Injective tri := by
  refine ⟨?_, ?_⟩
  · unfold StrictMono
    decide
  · unfold Function.Injective
    decide

/-- The minors at `A0`. -/
noncomputable def p0 : Fin 20 → ℝ :=
  ![1, 3 / 2, -1 / 2, -2, 2, -3 / 2, 1 / 2, -5 / 4, 19 / 4, -13 / 4, -1, -2, 3, -7 / 2, 5 / 2, -11 / 2, -11 / 2, 13 / 2, -7 / 2, 9]

/-- Coefficients of `s` in `minor k (A0 + s • V)`. -/
noncomputable def lin (V : Matrix (Fin 3) (Fin 3) ℝ) : Fin 20 → ℝ :=
  ![0,
    V 2 0,
    V 2 1,
    V 2 2,
    -V 1 0,
    -V 1 1,
    -V 1 2,
    -1 / 2 * V 1 0 - 3 / 2 * V 1 1 - 3 / 2 * V 2 0 - 2 * V 2 1,
    -2 * V 1 0 - 3 / 2 * V 1 2 + 1 / 2 * V 2 0 - 2 * V 2 2,
    -2 * V 1 1 + 1 / 2 * V 1 2 + 1 / 2 * V 2 1 + 3 / 2 * V 2 2,
    V 0 0,
    V 0 1,
    V 0 2,
    1 / 2 * V 0 0 + 3 / 2 * V 0 1 - 2 * V 2 0 + V 2 1,
    2 * V 0 0 + 3 / 2 * V 0 2 + 3 * V 2 0 + V 2 2,
    2 * V 0 1 - 1 / 2 * V 0 2 + 3 * V 2 1 + 2 * V 2 2,
    3 / 2 * V 0 0 + 2 * V 0 1 + 2 * V 1 0 - V 1 1,
    -1 / 2 * V 0 0 + 2 * V 0 2 - 3 * V 1 0 - V 1 2,
    -1 / 2 * V 0 1 - 3 / 2 * V 0 2 - 3 * V 1 1 - 2 * V 1 2,
    -13 / 4 * V 0 0 - 19 / 4 * V 0 1 - 5 / 4 * V 0 2 - 11 / 2 * V 1 0 - 5 / 2 * V 1 1 - 7 / 2 * V 1 2 - 7 / 2 * V 2 0 - 13 / 2 * V 2 1 - 11 / 2 * V 2 2]

/-- Coefficients of `s²`. -/
noncomputable def quad (V : Matrix (Fin 3) (Fin 3) ℝ) : Fin 20 → ℝ :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    V 1 0 * V 2 1 - V 1 1 * V 2 0,
    V 1 0 * V 2 2 - V 1 2 * V 2 0,
    V 1 1 * V 2 2 - V 1 2 * V 2 1,
    0,
    0,
    0,
    -V 0 0 * V 2 1 + V 0 1 * V 2 0,
    -V 0 0 * V 2 2 + V 0 2 * V 2 0,
    -V 0 1 * V 2 2 + V 0 2 * V 2 1,
    V 0 0 * V 1 1 - V 0 1 * V 1 0,
    V 0 0 * V 1 2 - V 0 2 * V 1 0,
    V 0 1 * V 1 2 - V 0 2 * V 1 1,
    -2 * V 0 0 * V 1 1 + 1 / 2 * V 0 0 * V 1 2 + 1 / 2 * V 0 0 * V 2 1 + 3 / 2 * V 0 0 * V 2 2 + 2 * V 0 1 * V 1 0 + 3 / 2 * V 0 1 * V 1 2 - 1 / 2 * V 0 1 * V 2 0 + 2 * V 0 1 * V 2 2 - 1 / 2 * V 0 2 * V 1 0 - 3 / 2 * V 0 2 * V 1 1 - 3 / 2 * V 0 2 * V 2 0 - 2 * V 0 2 * V 2 1 + 3 * V 1 0 * V 2 1 + 2 * V 1 0 * V 2 2 - 3 * V 1 1 * V 2 0 - V 1 1 * V 2 2 - 2 * V 1 2 * V 2 0 + V 1 2 * V 2 1]

/-- Coefficients of `s³`. -/
noncomputable def cubc (V : Matrix (Fin 3) (Fin 3) ℝ) : Fin 20 → ℝ :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    V 0 0 * V 1 1 * V 2 2 - V 0 0 * V 1 2 * V 2 1 - V 0 1 * V 1 0 * V 2 2 + V 0 1 * V 1 2 * V 2 0 + V 0 2 * V 1 0 * V 2 1 - V 0 2 * V 1 1 * V 2 0]

/-- The minors along a line. -/
theorem minor_line (V : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 20) (s : ℝ) :
    minor k (A0 + s • V) = cub p0 (lin V) (quad V) (cubc V) k s := by
  fin_cases k <;>
  · simp [minor, chart, tri, A0, Matrix.det_fin_three, cub, p0, lin, quad, cubc]
    try ring

theorem minor_A0 (k : Fin 20) : minor k A0 = p0 k := by
  have := minor_line 0 k 0
  simpa [cub] using this

theorem minor_values_pf :
    (fun k => minor k A0) =
      ![1, 3 / 2, -1 / 2, -2, 2, -3 / 2, 1 / 2, -5 / 4, 19 / 4, -13 / 4, -1, -2, 3, -7 / 2, 5 / 2, -11 / 2,
        -11 / 2, 13 / 2, -7 / 2, 9] :=
  funext minor_A0

theorem p0_ne (k : Fin 20) : p0 k ≠ 0 := by
  fin_cases k <;> simp [p0]

theorem sum_p0_sq : ∑ k, p0 k ^ 2 = 4435 / 16 := by
  rw [sum20]
  simp only [p0, Matrix.cons_val]
  norm_num

theorem sum_uStar : ∑ k, (uStar k : ℝ) = 23590337115 := by
  rw [sum20]
  simp only [uStar, Matrix.cons_val]
  norm_num

theorem Qsum_A0_pf :
    Qsum A0 = 4435 / 16 ∧ (∑ k, (uStar k : ℝ)) = 23590337115 ∧ (∑ k, (uStar k : ℝ)) / Qsum A0 = 85106064 := by
  have h : Qsum A0 = 4435 / 16 := by
    simp only [Qsum, minor_A0]
    exact sum_p0_sq
  refine ⟨h, sum_uStar, ?_⟩
  rw [h, sum_uStar]
  norm_num

theorem logL_line (u : Fin 20 → ℕ) (V : Matrix (Fin 3) (Fin 3) ℝ) :
    (fun s : ℝ => logL u (A0 + s • V)) = lineLog (fun k => (u k : ℝ)) p0 (lin V) (quad V) (cubc V) := by
  funext s
  simp only [logL, lineLog, Qsum, minor_line]

theorem deriv_line (u : Fin 20 → ℕ) (V : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ => logL u (A0 + s • V))
      (∑ k, (u k : ℝ) * (2 * lin V k / p0 k) - (∑ k, (u k : ℝ)) * ((∑ k, 2 * p0 k * lin V k) / ∑ k, p0 k ^ 2)) 0 := by
  rw [logL_line]
  exact hasDerivAt_lineLog_zero _ _ _ _ _ p0_ne

theorem critical_pf (V : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ => logL uStar (A0 + s • V)) 0 0 := by
  refine (deriv_line uStar V).congr_deriv ?_
  rw [sum_p0_sq, sum_uStar, sum20, sum20]
  simp only [uStar, p0, lin, Matrix.cons_val]
  push_cast
  ring

theorem hessian_pf (V : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (deriv fun s : ℝ => logL uStar (A0 + s • V))
      (∑ a, ∑ b, vec9 V a * Hq a b * vec9 V b) 0 := by
  rw [logL_line]
  refine (hasDerivAt_deriv_lineLog _ _ _ _ _ p0_ne).congr_deriv ?_
  rw [sum_p0_sq, sum_uStar, sum20, sum20, sum20]
  simp only [sum9]
  simp only [uStar, p0, lin, quad, vec9, Hq, Matrix.of_apply, Matrix.cons_val]
  push_cast
  ring

theorem form_W : ∑ a, ∑ b, vec9 W a * Hq a b * vec9 W b = 29728733173152154 / 16869853 := by
  simp only [sum9]
  simp only [vec9, W, Hq, Matrix.of_apply, Matrix.cons_val]
  norm_num

theorem form_J : ∑ a, ∑ b, vec9 J a * Hq a b * vec9 J b = -1309046119051123195 / 2595362 := by
  simp only [sum9]
  simp only [vec9, J, Hq, Matrix.of_apply, Matrix.cons_val]
  norm_num

theorem second_W_pf :
    HasDerivAt (deriv fun s : ℝ => logL uStar (A0 + s • W)) (29728733173152154 / 16869853) 0 :=
  form_W ▸ hessian_pf W

theorem second_J_pf :
    HasDerivAt (deriv fun s : ℝ => logL uStar (A0 + s • J)) (-1309046119051123195 / 2595362) 0 :=
  form_J ▸ hessian_pf J

end FriedmanSaddle.Work
