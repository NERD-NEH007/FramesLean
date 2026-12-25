import FriedmanSaddle.Release

/-!
Checks that must be able to fail: other data, the opposite sign, off-by-one values, the two hypotheses of
`hess_negDef8`, and the direction `J` in place of `W`. All are proved.
-/
namespace FriedmanSaddle.Controls
open Matrix Filter Topology

/-- With `u_0` raised by one the derivative along `W` is `-644 / 4435`. -/
theorem other_data :
    HasDerivAt (fun s : ℝ => logL (uStar + Pi.single 0 1) (A0 + s • W)) (-644 / 4435) 0 := by
  refine (FriedmanSaddle.Work.deriv_line (uStar + Pi.single 0 1) W).congr_deriv ?_
  rw [FriedmanSaddle.Work.sum_p0_sq, FriedmanSaddle.Work.sum20, FriedmanSaddle.Work.sum20, FriedmanSaddle.Work.sum20]
  simp only [Pi.add_apply, Pi.single_apply, uStar, FriedmanSaddle.Work.p0, FriedmanSaddle.Work.lin, W, Matrix.of_apply,
    Matrix.cons_val, Fin.reduceEq, if_true, if_false]
  norm_num

theorem other_data_not_critical :
    ¬ HasDerivAt (fun s : ℝ => logL (uStar + Pi.single 0 1) (A0 + s • W)) 0 0 := fun h => by
  have := other_data.unique h
  norm_num at this

theorem not_opposite_sign :
    ¬ HasDerivAt (deriv fun s : ℝ => logL uStar (A0 + s • W)) (-(29728733173152154 / 16869853)) 0 := fun h => by
  have := FriedmanSaddle.Release.second_W.unique h
  norm_num at this

theorem not_Qsum_off_by_one : Qsum A0 ≠ 4436 / 16 := by
  rw [FriedmanSaddle.Release.Qsum_A0.1]
  norm_num

theorem not_minor_off_by_one : minor 19 A0 ≠ 8 := by
  have h : minor 19 A0 = 9 := congrFun FriedmanSaddle.Release.minor_values 19
  rw [h]
  norm_num

/-- The form is positive at `vec9 W`. -/
theorem form_pos_W : 0 < ∑ a, ∑ b, vec9 W a * Hq a b * vec9 W b := by
  rw [FriedmanSaddle.Work.form_W]
  norm_num

theorem vec9_W_last : vec9 W 8 = 2 := rfl

/-- `hess_negDef8` without `h8` is false. -/
theorem not_negDef8_without_h8 : ¬ ∀ v : Fin 9 → ℝ, v ≠ 0 → ∑ a, ∑ b, v a * Hq a b * v b < 0 := fun h => by
  refine lt_asymm form_pos_W (h (vec9 W) fun h0 => ?_)
  have := congrFun h0 8
  rw [vec9_W_last, Pi.zero_apply] at this
  norm_num at this

/-- `hess_negDef8` without `hv` is false. -/
theorem not_negDef8_without_hv : ¬ ∀ v : Fin 9 → ℝ, v 8 = 0 → ∑ a, ∑ b, v a * Hq a b * v b < 0 := fun h => by
  have := h 0 rfl
  simp at this

theorem single_ne_zero : (Pi.single 0 1 : Fin 9 → ℝ) ≠ 0 := fun h => by
  have := congrFun h 0
  simp at this

/-- The hypotheses of `hess_negDef8` are satisfiable, and its conclusion there. -/
theorem negDef8_satisfiable :
    (Pi.single 0 1 : Fin 9 → ℝ) 8 = 0 ∧ (Pi.single 0 1 : Fin 9 → ℝ) ≠ 0 ∧
      ∑ a, ∑ b, (Pi.single 0 1 : Fin 9 → ℝ) a * Hq a b * (Pi.single 0 1 : Fin 9 → ℝ) b < 0 :=
  have h8 : (Pi.single 0 1 : Fin 9 → ℝ) 8 = 0 := Pi.single_eq_of_ne (by decide) 1
  ⟨h8, single_ne_zero, FriedmanSaddle.Release.hess_negDef8 _ h8 single_ne_zero⟩

/-- `hess_nondegenerate` without `hv` is false. -/
theorem not_nondegenerate_without_hv : ¬ ∀ v : Fin 9 → ℝ, v = 0 := fun h => single_ne_zero (h _)

/-- `along_W` with `J` in place of `W` is false. -/
theorem not_along_J_min : ¬ ∀ᶠ s in 𝓝[≠] (0 : ℝ), logL uStar A0 < logL uStar (A0 + s • J) := fun h => by
  obtain ⟨s, h1, h2⟩ := (h.and FriedmanSaddle.Release.along_J).exists
  exact lt_asymm h1 h2

/-- `along_J` with `W` in place of `J` is false. -/
theorem not_along_W_max : ¬ ∀ᶠ s in 𝓝[≠] (0 : ℝ), logL uStar (A0 + s • W) < logL uStar A0 := fun h => by
  obtain ⟨s, h1, h2⟩ := (h.and FriedmanSaddle.Release.along_W).exists
  exact lt_asymm h1 h2

end FriedmanSaddle.Controls
