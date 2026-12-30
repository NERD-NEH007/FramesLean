import DeficitIdentity.Proof
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
The three controls: each is a pinned theorem with one hypothesis left out, and the proof that it is false. Last, instances
that satisfy every hypothesis of the last pinned theorem.
-/

namespace DeficitIdentity.Controls

/-- Control 1. `x 0 = x 1 ^ 2`, `F = (1, 1)`, `x = (4, 2)`, `lam = 1`, `w = (0, 3/2)`. The left side is `3/2 log
(5/2)`, the right side is `log (5/4)`. -/
theorem deficit_identity_without_hw :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → Rel ex ey F →
    Rel ex ey x → (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) →
    G w F - G w x = K F x + ∑ ρ, lam ρ * B ex ey F x ρ := by
  intro h
  have hB : B (fun _ : Fin 1 => ![1, 0]) (fun _ (_ : Fin 1) => ![0, 2]) (![1, 1] : Fin 2 → ℝ) ![4, 2] 0 = 0 := by
    simp [B, theta, mono]
  have hK := Work.size_step_pf (![1, 1] : Fin 2 → ℝ) ![4, 2] (fun S => by fin_cases S <;> norm_num)
    (fun S => by fin_cases S <;> norm_num)
  have h1 := h (Fin 2) (Fin 1) (fun _ => Fin 1) (fun _ => ![1, 0]) (fun _ _ => ![0, 2]) ![1, 1] ![4, 2] ![0, 3 / 2]
    (fun _ => 1) (fun S => by fin_cases S <;> norm_num) (fun S => by fin_cases S <;> norm_num)
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun S => by fin_cases S <;> norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
  simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hB] at h1
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h20 : Real.log 20 = 2 * Real.log 2 + Real.log 5 := by
    rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h5 : Real.log 2 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num [G, share, eta, Fin.sum_univ_succ, h4, h20, Work.log_one_div] at h1 hK
  linarith

/-- Control 2. No relation, `F = (1, 2)`, `w = share F = (1/5, 4/5)`, `x = (1, 1)`. Both shares of `x` are `1/2`. -/
theorem least_share_le_without_htie :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → Rel ex ey F →
    Rel ex ey x → ∑ S, w S = 1 → (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) → (∀ ρ, 0 ≤ lam ρ) →
    (∀ S, 0 ≤ w S) → (∃ S, ∀ U, share x S ≤ share F U) := by
  intro h
  obtain ⟨S, hS⟩ := h (Fin 2) (Fin 0) (fun _ => Fin 0) (fun ρ => ρ.elim0)
    (fun ρ => ρ.elim0) ![1, 2] ![1, 1] ![1 / 5, 4 / 5]
    (fun ρ => ρ.elim0) (fun S => by fin_cases S <;> norm_num) (fun S => by fin_cases S <;> norm_num)
    (fun ρ => ρ.elim0) (fun ρ => ρ.elim0)
    (by norm_num [Fin.sum_univ_succ])
    (fun S => by fin_cases S <;> norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun ρ => ρ.elim0) (fun S => by fin_cases S <;> norm_num)
  have h1 := hS 0
  fin_cases S <;> norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ] at h1

/-- Control 3. `x 0 = x 1 + x 2`, `F = (2, 1, 1)`, `x = (3, 2, 1)`, `lam = -2`, `w = (5/3, -1/3, -1/3)`. -/
theorem G_le_of_lam_nonneg_without_hlam :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → Rel ex ey F →
    Rel ex ey x → ∑ S, w S = 1 → (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) → G w x ≤ G w F := by
  intro h
  have h1 := h (Fin 3) (Fin 1) (fun _ => Fin 2) (fun _ => ![1, 0, 0]) (fun _ => ![![0, 1, 0], ![0, 0, 1]])
    ![2, 1, 1] ![3, 2, 1] ![5 / 3, -1 / 3, -1 / 3] (fun _ => -2)
    (fun S => by fin_cases S <;> norm_num) (fun S => by fin_cases S <;> norm_num)
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (by norm_num [Fin.sum_univ_succ])
    (fun S => by fin_cases S <;> norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
  rw [Work.G_eq (fun S => by fin_cases S <;> norm_num) (by norm_num [Fin.sum_univ_succ]),
    Work.G_eq (fun S => by fin_cases S <;> norm_num) (by norm_num [Fin.sum_univ_succ])] at h1
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h14 : Real.log 14 = Real.log 2 + Real.log 7 := by
    rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h7 : 12 * Real.log 2 + 3 * Real.log 7 < 13 * Real.log 3 := by
    have h8 : Real.log (2 ^ 12 * 7 ^ 3) < Real.log (3 ^ 13) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow] at h8
    exact_mod_cast h8
  norm_num [Fin.sum_univ_succ, h6, h14] at h1
  linarith

/-- Satisfiability: no relation, `F = (1, 1)`, `w =
  (1/2, 1/2)` meet every hypothesis of the last pinned theorem, for every
positive `x`. -/
theorem least_share_le_satisfiable (x : Fin 2 → ℝ) (hx : ∀ S, 0 < x S) :
    ∃ (ex : Fin 0 → Fin 2 → ℕ) (ey : (ρ : Fin 0) → Fin 0 → Fin 2 → ℕ) (F w : Fin 2 → ℝ) (lam : Fin 0 → ℝ),
      F = ![1, 1] ∧ w = ![1 / 2, 1 / 2] ∧
      (∀ S, 0 < F S) ∧ (∀ S, 0 < x S) ∧ Rel ex ey F ∧ Rel ex ey x ∧ ∑ S, w S = 1 ∧
      (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) ∧ (∀ ρ, 0 ≤ lam ρ) ∧ (∀ S, 0 ≤ w S) ∧
      (∀ S, w S ≠ 0 → ∀ U, share F S ≤ share F U) :=
  ⟨(fun ρ => ρ.elim0), (fun ρ => ρ.elim0), ![1, 1], ![1 / 2, 1 / 2], (fun ρ => ρ.elim0), rfl, rfl,
    (fun S => by fin_cases S <;> norm_num), hx, (fun ρ => ρ.elim0), (fun ρ => ρ.elim0),
    (by norm_num [Fin.sum_univ_succ]),
    (fun S => by fin_cases S <;> norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ]),
    (fun ρ => ρ.elim0), (fun S => by fin_cases S <;> norm_num),
    fun S _ U => by fin_cases S <;> fin_cases U <;> norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ]⟩

/-- Satisfiability with a relation and a positive multiplier: `x 0 = x 1 + x 2`, `F = (2, 1, 1)`, `x = (3, 2, 1)`,
`w = (0, 1/2, 1/2)`, `lam = 4/3`. -/
theorem least_share_le_satisfiable_rel :
    ∃ (ex : Fin 1 → Fin 3 → ℕ) (ey : (ρ : Fin 1) → Fin 2 → Fin 3 → ℕ) (F x w : Fin 3 → ℝ) (lam : Fin 1 → ℝ),
      F = ![2, 1, 1] ∧ x = ![3, 2, 1] ∧ (∀ ρ, 0 < lam ρ) ∧
      (∀ S, 0 < F S) ∧ (∀ S, 0 < x S) ∧ Rel ex ey F ∧ Rel ex ey x ∧ ∑ S, w S = 1 ∧
      (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) ∧ (∀ ρ, 0 ≤ lam ρ) ∧ (∀ S, 0 ≤ w S) ∧
      (∀ S, w S ≠ 0 → ∀ U, share F S ≤ share F U) :=
  ⟨fun _ => ![1, 0, 0], fun _ => ![![0, 1, 0], ![0, 0, 1]], ![2, 1, 1], ![3, 2, 1], ![0, 1 / 2, 1 / 2], fun _ => 4 / 3,
    rfl, rfl, (fun _ => by norm_num), (fun S => by fin_cases S <;> norm_num), (fun S => by fin_cases S <;> norm_num),
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ]),
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ]),
    (by norm_num [Fin.sum_univ_succ]),
    (fun S => by fin_cases S <;> norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ]),
    (fun _ => by norm_num),
    (fun S => by fin_cases S <;> norm_num),
    (fun S hS U => by
    fin_cases S <;> fin_cases U <;> first |
      (norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ]; done) | exact absurd rfl hS)⟩

end DeficitIdentity.Controls
