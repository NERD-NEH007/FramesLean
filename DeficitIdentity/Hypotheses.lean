import DeficitIdentity.Proof
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Which hypotheses of the nine theorems are needed. First the ones that are not: proofs without them. Then every other
hypothesis, except the three of `Controls.lean`: a pinned theorem with that one hypothesis left out, and the proof that it
is false.
-/

namespace DeficitIdentity.Hypotheses

variable {T R : Type*} {J : R → Type*} [Fintype T] [∀ ρ, Fintype (J ρ)]

/-! ### Hypotheses that are not needed. `Fintype R` is dropped as well where the statement has no sum over `R`. -/

theorem relation_step_no_hrF (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrx : Rel ex ey x) (ρ : R) :
    ∑ S, avec ex ey F ρ S * eta F x S = B ex ey F x ρ :=
  Work.relation_step_weak ex ey F x hF hx hrx ρ

theorem deficit_identity_no_hrF [Fintype R] (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ)
  (lam : R → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrx : Rel ex ey x)
    (hw : ∑ S, w S = 1) (hbal : ∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) :
    G w F - G w x = K F x + ∑ ρ, lam ρ * B ex ey F x ρ :=
  Work.deficit_identity_weak ex ey F x w lam hF hx hrx hw hbal

theorem K_nonneg_no_hF_hx (F x : T → ℝ) : 0 ≤ K F x :=
  Work.K_nonneg_weak F x

theorem B_nonneg_no_hx (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ)
    (hF : ∀ S, 0 < F S) (hrF : Rel ex ey F) (ρ : R) : 0 ≤ B ex ey F x ρ :=
  Work.B_nonneg_weak ex ey F x hF hrF ρ

/-! ### Hypotheses that are needed: the two steps -/

/-- `x 0 = x 1`, `F = (0, 0)`, `x = (2, 2)`. -/
theorem relation_step_without_hF :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ), (∀ S, 0 < x S) → Rel ex ey F → Rel ex ey x → ∀ ρ : R,
    ∑ S, avec ex ey F ρ S * eta F x S = B ex ey F x ρ := by
  intro h
  have h1 := h (Fin 2) (Fin 1) (fun _ => Fin 1) (fun _ => ![1, 0]) (fun _ _ => ![0, 1]) ![0, 0] ![2, 2]
    (fun S => by fin_cases S <;> norm_num)
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ]) 0
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num [avec, eta, B, theta, tau, mono, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1

/-- `x 0 = x 1 + x 2`, `F = (2, 1, 1)`, `x = (0, 0, 0)`. -/
theorem relation_step_without_hx :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ), (∀ S, 0 < F S) → Rel ex ey F → Rel ex ey x → ∀ ρ : R,
    ∑ S, avec ex ey F ρ S * eta F x S = B ex ey F x ρ := by
  intro h
  have h1 := h (Fin 3) (Fin 1) (fun _ => Fin 2) (fun _ => ![1, 0, 0])
    (fun _ => ![![0, 1, 0], ![0, 0, 1]]) ![2, 1, 1] ![0, 0, 0]
    (fun S => by fin_cases S <;> norm_num) (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ]) 0
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num [avec, eta, B, theta, tau, mono, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1

/-- `x 0 = x 1`, `F = (1, 1)`, `x = (2, 1)`. -/
theorem relation_step_without_hrx :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → Rel ex ey F → ∀ ρ : R,
    ∑ S, avec ex ey F ρ S * eta F x S = B ex ey F x ρ := by
  intro h
  have h1 := h (Fin 2) (Fin 1) (fun _ => Fin 1) (fun _ => ![1, 0]) (fun _ _ => ![0, 1]) ![1, 1] ![2, 1]
    (fun S => by fin_cases S <;> norm_num) (fun S => by fin_cases S <;> norm_num)
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ]) 0
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num [avec, eta, B, theta, tau, mono, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1

/-- One coordinate, `F = 0`, `x = 2`. -/
theorem size_step_without_hF :
    ¬ ∀ (T : Type) [Fintype T] (F x : T → ℝ), (∀ S, 0 < x S) →
    Real.log (∑ S, x S ^ 2) - Real.log (∑ S, F S ^ 2) = 2 * ∑ S, share F S * eta F x S + K F x := by
  intro h
  have h1 := h (Fin 1) ![0] ![2] (fun S => by fin_cases S; norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num [share, K, eta, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1

/-- `F = (1, 1)`, `x = (0, 0)`. -/
theorem size_step_without_hx :
    ¬ ∀ (T : Type) [Fintype T] (F x : T → ℝ), (∀ S, 0 < F S) →
    Real.log (∑ S, x S ^ 2) - Real.log (∑ S, F S ^ 2) = 2 * ∑ S, share F S * eta F x S + K F x := by
  intro h
  have h1 := h (Fin 2) ![1, 1] ![0, 0] (fun S => by fin_cases S <;> norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num [share, K, eta, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1

/-! ### The identity -/

/-- No relation, `F = (1, 0)`, `w = (1, 0)`, `x = (1, 1)`. -/
theorem deficit_identity_without_hF :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < x S) → Rel ex ey F → Rel ex ey x →
    ∑ S, w S = 1 → (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) →
    G w F - G w x = K F x + ∑ ρ, lam ρ * B ex ey F x ρ := by
  intro h
  have h1 := h (Fin 2) (Fin 0) (fun _ => Fin 0) (fun ρ => ρ.elim0) (fun ρ => ρ.elim0) ![1, 0] ![1, 1] ![1, 0]
    (fun ρ => ρ.elim0) (fun S => by fin_cases S <;> norm_num) (fun ρ => ρ.elim0) (fun ρ => ρ.elim0)
    (by norm_num [Fin.sum_univ_succ])
    (fun S => by fin_cases S <;> norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num [G, share, K, eta, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1

/-- No relation, `F = (1, 1)`, `w = (1/2, 1/2)`, `x = (0, 0)`. -/
theorem deficit_identity_without_hx :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < F S) → Rel ex ey F → Rel ex ey x →
    ∑ S, w S = 1 → (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) →
    G w F - G w x = K F x + ∑ ρ, lam ρ * B ex ey F x ρ := by
  intro h
  have h1 := h (Fin 2) (Fin 0) (fun _ => Fin 0) (fun ρ => ρ.elim0) (fun ρ => ρ.elim0) ![1, 1] ![0, 0] ![1 / 2, 1 / 2]
    (fun ρ => ρ.elim0) (fun S => by fin_cases S <;> norm_num) (fun ρ => ρ.elim0) (fun ρ => ρ.elim0)
    (by norm_num [Fin.sum_univ_succ])
    (fun S => by fin_cases S <;> norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num [G, share, K, eta, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1

/-- `x 0 = x 1 + x 2`, `F = (2, 1, 1)`, `x = (1, 1, 1)`, `w = (0, 1/2, 1/2)`, `lam = 4/3`. The left side is
negative. -/
theorem deficit_identity_without_hrx :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → Rel ex ey F →
    ∑ S, w S = 1 → (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) →
    G w F - G w x = K F x + ∑ ρ, lam ρ * B ex ey F x ρ := by
  intro h
  have h1 := h (Fin 3) (Fin 1) (fun _ => Fin 2) (fun _ => ![1, 0, 0]) (fun _ => ![![0, 1, 0], ![0, 0, 1]])
    ![2, 1, 1] ![1, 1, 1] ![0, 1 / 2, 1 / 2] (fun _ => 4 / 3) (fun S => by fin_cases S <;> norm_num)
    (fun S => by fin_cases S <;> norm_num) (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (by norm_num [Fin.sum_univ_succ])
    (fun S => by fin_cases S <;> norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
  have hK := Work.K_nonneg_weak (![2, 1, 1] : Fin 3 → ℝ) ![1, 1, 1]
  have hB := Work.B_nonneg_weak (fun _ : Fin 1 => ![1, 0, 0]) (fun _ => ![![0, 1, 0], ![0, 0, 1]])
    (![2, 1, 1] : Fin 3 → ℝ) ![1, 1, 1] (fun S => by fin_cases S <;> norm_num)
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ]) 0
  have h2 : Real.log 3 < Real.log 6 := Real.log_lt_log (by norm_num) (by norm_num)
  simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero] at h1
  norm_num [G, share, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1
  linarith

/-- No relation, `F = (1, 2)`, `x = (1, 1)`, `w = (1, 0)`. The left side is negative. -/
theorem deficit_identity_without_hbal :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → Rel ex ey F →
    Rel ex ey x → ∑ S, w S = 1 → G w F - G w x = K F x + ∑ ρ, lam ρ * B ex ey F x ρ := by
  intro h
  have h1 := h (Fin 2) (Fin 0) (fun _ => Fin 0) (fun ρ => ρ.elim0) (fun ρ => ρ.elim0) ![1, 2] ![1, 1] ![1, 0]
    (fun ρ => ρ.elim0) (fun S => by fin_cases S <;> norm_num) (fun S => by fin_cases S <;> norm_num)
    (fun ρ => ρ.elim0) (fun ρ => ρ.elim0) (by norm_num [Fin.sum_univ_succ])
  have hK := Work.K_nonneg_weak (![1, 2] : Fin 2 → ℝ) ![1, 1]
  have h2 : Real.log 2 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
  norm_num [G, share, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1
  linarith

/-! ### The KL forms and the signs -/

/-- `F = (1, 0)`, `x = (1, 1)`. -/
theorem K_eq_kl_without_hF :
    ¬ ∀ (T : Type) [Fintype T] (F x : T → ℝ), (∀ S, 0 < x S) →
    K F x = ∑ S, share F S * Real.log (share F S / share x S) := by
  intro h
  have h1 := h (Fin 2) ![1, 0] ![1, 1] (fun S => by fin_cases S <;> norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num [share, K, eta, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1
  linarith

/-- `F = (1, 1)`, `x = (1, 0)`. -/
theorem K_eq_kl_without_hx :
    ¬ ∀ (T : Type) [Fintype T] (F x : T → ℝ), (∀ S, 0 < F S) →
    K F x = ∑ S, share F S * Real.log (share F S / share x S) := by
  intro h
  have h1 := h (Fin 2) ![1, 1] ![1, 0] (fun S => by fin_cases S <;> norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num [share, K, eta, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1

/-- `x 0 = x 1 + x 2`, `F = (1, 1, 0)`, `x = (2, 1, 1)`. -/
theorem B_eq_kl_without_hF :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ), (∀ S, 0 < x S) → Rel ex ey F → Rel ex ey x → ∀ ρ : R,
    B ex ey F x ρ = ∑ j, theta ex ey F ρ j * Real.log (theta ex ey F ρ j / theta ex ey x ρ j) := by
  intro h
  have h1 := h (Fin 3) (Fin 1) (fun _ => Fin 2) (fun _ => ![1, 0, 0])
    (fun _ => ![![0, 1, 0], ![0, 0, 1]]) ![1, 1, 0] ![2, 1, 1]
    (fun S => by fin_cases S <;> norm_num) (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ]) 0
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num [B, theta, tau, eta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1
  linarith

/-- `x 0 = x 1 + x 2`, `F = (2, 1, 1)`, `x = (1, 1, 0)`. -/
theorem B_eq_kl_without_hx :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ), (∀ S, 0 < F S) → Rel ex ey F → Rel ex ey x → ∀ ρ : R,
    B ex ey F x ρ = ∑ j, theta ex ey F ρ j * Real.log (theta ex ey F ρ j / theta ex ey x ρ j) := by
  intro h
  have h1 := h (Fin 3) (Fin 1) (fun _ => Fin 2) (fun _ => ![1, 0, 0])
    (fun _ => ![![0, 1, 0], ![0, 0, 1]]) ![2, 1, 1] ![1, 1, 0]
    (fun S => by fin_cases S <;> norm_num) (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ]) 0
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num [B, theta, tau, eta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1

/-- `x 0 = x 1`, `F = (2, 1)`, `x = (1, 1)`. -/
theorem B_eq_kl_without_hrF :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → Rel ex ey x → ∀ ρ : R,
    B ex ey F x ρ = ∑ j, theta ex ey F ρ j * Real.log (theta ex ey F ρ j / theta ex ey x ρ j) := by
  intro h
  have h1 := h (Fin 2) (Fin 1) (fun _ => Fin 1) (fun _ => ![1, 0]) (fun _ _ => ![0, 1]) ![2, 1] ![1, 1]
    (fun S => by fin_cases S <;> norm_num) (fun S => by fin_cases S <;> norm_num)
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ]) 0
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num [B, theta, tau, eta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1

/-- `x 0 = x 1`, `F = (1, 1)`, `x = (2, 1)`. -/
theorem B_eq_kl_without_hrx :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → Rel ex ey F → ∀ ρ : R,
    B ex ey F x ρ = ∑ j, theta ex ey F ρ j * Real.log (theta ex ey F ρ j / theta ex ey x ρ j) := by
  intro h
  have h1 := h (Fin 2) (Fin 1) (fun _ => Fin 1) (fun _ => ![1, 0]) (fun _ _ => ![0, 1]) ![1, 1] ![2, 1]
    (fun S => by fin_cases S <;> norm_num) (fun S => by fin_cases S <;> norm_num)
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ]) 0
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num [B, theta, tau, eta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1
  linarith

/-- `x 0 = x 1 + x 2`, `F = (1, 2, -1)`, `x = (1, 2, 3/2)`. The value is `log (3/4)`. -/
theorem B_nonneg_without_hF :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ), (∀ S, 0 < x S) → Rel ex ey F → ∀ ρ : R, 0 ≤ B ex ey F x ρ := by
  intro h
  have h1 := h (Fin 3) (Fin 1) (fun _ => Fin 2) (fun _ => ![1, 0, 0])
    (fun _ => ![![0, 1, 0], ![0, 0, 1]]) ![1, 2, -1] ![1, 2, 3 / 2]
    (fun S => by fin_cases S <;> norm_num) (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ]) 0
  have h2 : Real.log (1 / 2) + Real.log (3 / 2) < 0 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_neg (by norm_num) (by norm_num)
  have h3 : Real.exp (Real.log (3 / 2)) = 3 / 2 := Real.exp_log (by norm_num)
  norm_num [B, theta, tau, eta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ, h3, Work.log_one_div] at h1 h2
  linarith

/-- `x 0 = x 1`, `F = x = (2, 1)`. The value is `-log 2`. -/
theorem B_nonneg_without_hrF :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → ∀ ρ : R, 0 ≤ B ex ey F x ρ := by
  intro h
  have h1 := h (Fin 2) (Fin 1) (fun _ => Fin 1) (fun _ => ![1, 0]) (fun _ _ => ![0, 1]) ![2, 1] ![2, 1]
    (fun S => by fin_cases S <;> norm_num) (fun S => by fin_cases S <;> norm_num) 0
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num [B, theta, tau, eta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1
  linarith

/-! ### The two corollaries. Most examples serve for both. -/

/-- `F = (-t, 1)` and `x = (s, 1)`, with `2 t ^ 4 - t ^ 5 = 1` and `2 s ^ 4 + s ^ 5 = 1`, both satisfy the relation
`x 1 ^ 5 = x 0 ^ 4 * x 1 + x 0 ^ 4 * x 1 + x 0 ^ 5`. -/
lemma roots : ∃ t s : ℝ, 19 / 10 ≤ t ∧ 7 / 10 ≤ s ∧ s ≤ 9 / 10 ∧ 2 * t ^ 4 - t ^ 5 = 1 ∧ 2 * s ^ 4 + s ^ 5 = 1 := by
  obtain ⟨t, ht, h1⟩ := intermediate_value_Icc' (by norm_num : (19 / 10 : ℝ) ≤ 39 / 20)
    (by fun_prop : ContinuousOn (fun t : ℝ => 2 * t ^ 4 - t ^ 5) (Set.Icc (19 / 10) (39 / 20)))
    (show (1 : ℝ) ∈ Set.Icc _ _ by norm_num)
  obtain ⟨s, hs, h2⟩ := intermediate_value_Icc (by norm_num : (7 / 10 : ℝ) ≤ 9 / 10)
    (by fun_prop : ContinuousOn (fun s : ℝ => 2 * s ^ 4 + s ^ 5) (Set.Icc (7 / 10) (9 / 10)))
    (show (1 : ℝ) ∈ Set.Icc _ _ by norm_num)
  exact ⟨t, s, ht.1, hs.1, hs.2, h1, h2⟩

/-- `x 1 ^ 5 = x 0 ^ 4 * x 1 + x 0 ^ 4 * x 1 + x 0 ^ 5`, `F = (-t, 1)`, `x = (s, 1)` as in `roots`, `w = (0, 1)`. -/
theorem G_le_of_lam_nonneg_without_hF :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < x S) → Rel ex ey F → Rel ex ey x →
    ∑ S, w S = 1 → (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) → (∀ ρ, 0 ≤ lam ρ) →
    G w x ≤ G w F := by
  intro h
  obtain ⟨t, s, ht, hs, hs', h5, h6⟩ := roots
  have h4 : (19 / 10 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht 4
  have hd : 2 * t ^ 4 - 5 ≠ 0 := by norm_num at h4; intro h0; linarith
  have h7 : t ^ 5 = 2 * t ^ 4 - 1 := by linarith
  have hn5 : (-t) ^ 5 = -(2 * t ^ 4 - 1) := by rw [Odd.neg_pow (by decide), h7]
  have hn4 : (-t) ^ 4 = t ^ 4 := Even.neg_pow (by decide) t
  have hs2 : s ^ 5 = 1 - 2 * s ^ 4 := by linarith
  have hp : 0 < t ^ 2 + 1 := by positivity
  have h1 := h (Fin 2) (Fin 1) (fun _ => Fin 3) (fun _ => ![0, 5]) (fun _ => ![![4, 1], ![4, 1], ![5, 0]])
    ![-t, 1] ![s, 1] ![0, 1] (fun _ => 2 * t ^ 2 / ((t ^ 2 + 1) * (2 * t ^ 4 - 5)))
    (fun S => by
      fin_cases S
      · norm_num; linarith
      · norm_num)
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ, hn5, hn4]; ring)
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ, hs2]; ring) (by norm_num [Fin.sum_univ_succ])
    (fun S => by fin_cases S <;>
      norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ, hn5, hn4] <;> field_simp <;> ring)
    (fun _ => div_nonneg (by positivity) (mul_nonneg hp.le (by norm_num at h4; linarith)))
  have hq : 0 < s ^ 2 + 1 := by positivity
  have h2 : Real.log (1 / (t ^ 2 + 1)) < Real.log (1 / (s ^ 2 + 1)) :=
    Real.log_lt_log (by positivity) (one_div_lt_one_div_of_lt hq (by nlinarith))
  norm_num [G, share, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1 h2
  linarith

/-- `x 1 ^ 5 = x 0 ^ 4 * x 1 + x 0 ^ 4 * x 1 + x 0 ^ 5`, `F = (-t, 1)`, `x = (s, 1)` as in `roots`, `w = (0, 1)`. -/
theorem least_share_le_without_hF :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < x S) → Rel ex ey F → Rel ex ey x →
    ∑ S, w S = 1 → (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) → (∀ ρ, 0 ≤ lam ρ) →
    (∀ S, 0 ≤ w S) → (∀ S, w S ≠ 0 → ∀ U, share F S ≤ share F U) → (∃ S, ∀ U, share x S ≤ share F U) := by
  intro h
  obtain ⟨t, s, ht, hs, hs', h5, h6⟩ := roots
  have h4 : (19 / 10 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht 4
  have hd : 2 * t ^ 4 - 5 ≠ 0 := by norm_num at h4; intro h0; linarith
  have h7 : t ^ 5 = 2 * t ^ 4 - 1 := by linarith
  have hn5 : (-t) ^ 5 = -(2 * t ^ 4 - 1) := by rw [Odd.neg_pow (by decide), h7]
  have hn4 : (-t) ^ 4 = t ^ 4 := Even.neg_pow (by decide) t
  have hs2 : s ^ 5 = 1 - 2 * s ^ 4 := by linarith
  have hp : 0 < t ^ 2 + 1 := by positivity
  obtain ⟨S, hS⟩ := h (Fin 2) (Fin 1) (fun _ => Fin 3) (fun _ => ![0, 5]) (fun _ => ![![4, 1], ![4, 1], ![5, 0]])
    ![-t, 1] ![s, 1] ![0, 1] (fun _ => 2 * t ^ 2 / ((t ^ 2 + 1) * (2 * t ^ 4 - 5)))
    (fun S => by
      fin_cases S
      · norm_num; linarith
      · norm_num)
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ, hn5, hn4]; ring)
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ, hs2]; ring) (by norm_num [Fin.sum_univ_succ])
    (fun S => by fin_cases S <;>
      norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ, hn5, hn4] <;> field_simp <;> ring)
    (fun _ => div_nonneg (by positivity) (mul_nonneg hp.le (by norm_num at h4; linarith)))
    (fun S => by fin_cases S <;> norm_num)
    (fun S hS U => by
      fin_cases S <;> fin_cases U <;> first
        | (norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ]; done)
        | exact absurd rfl hS
        | (norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ]; rw [← one_div]
           exact div_le_div_of_nonneg_right (by nlinarith) hp.le))
  have hq : 0 < s ^ 2 + 1 := by positivity
  have h1 := hS 1
  fin_cases S
  · have h2 : 1 / (t ^ 2 + 1) < s ^ 2 / (s ^ 2 + 1) := by
      rw [div_lt_div_iff₀ hp hq]; nlinarith [mul_le_mul hs ht (by norm_num) (by linarith)]
    norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ] at h1 h2
    linarith
  · have h2 : 1 / (t ^ 2 + 1) < 1 / (s ^ 2 + 1) := one_div_lt_one_div_of_lt hq (by nlinarith)
    norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ] at h1 h2
    linarith

/-- `x 0 ^ 2 = x 0 * x 1 + x 1 ^ 2 + x 1 ^ 2`, `F = (2, 1)`, `x = (-1, 1)`, `w = (0, 1)`, `lam = 16/15`. -/
theorem G_le_of_lam_nonneg_without_hx :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < F S) → Rel ex ey F → Rel ex ey x →
    ∑ S, w S = 1 → (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) → (∀ ρ, 0 ≤ lam ρ) →
    G w x ≤ G w F := by
  intro h
  have h1 := h (Fin 2) (Fin 1) (fun _ => Fin 3) (fun _ => ![2, 0]) (fun _ => ![![1, 1], ![0, 2], ![0, 2]])
    ![2, 1] ![-1, 1] ![0, 1] (fun _ => 16 / 15)
    (fun S => by fin_cases S <;> norm_num) (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ]) (by norm_num [Fin.sum_univ_succ])
    (fun S => by fin_cases S <;> norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num)
  have h2 : Real.log (1 / 5) < Real.log (1 / 2) := Real.log_lt_log (by norm_num) (by norm_num)
  norm_num [G, share, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1 h2
  linarith

/-- `x 0 ^ 2 = x 0 * x 1 + x 1 ^ 2 + x 1 ^ 2`, `F = (2, 1)`, `x = (-1, 1)`, `w = (0, 1)`, `lam = 16/15`. -/
theorem least_share_le_without_hx :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < F S) → Rel ex ey F → Rel ex ey x →
    ∑ S, w S = 1 → (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) → (∀ ρ, 0 ≤ lam ρ) →
    (∀ S, 0 ≤ w S) → (∀ S, w S ≠ 0 → ∀ U, share F S ≤ share F U) → (∃ S, ∀ U, share x S ≤ share F U) := by
  intro h
  obtain ⟨S, hS⟩ := h (Fin 2) (Fin 1) (fun _ => Fin 3) (fun _ => ![2, 0]) (fun _ => ![![1, 1], ![0, 2], ![0, 2]])
    ![2, 1] ![-1, 1] ![0, 1] (fun _ => 16 / 15)
    (fun S => by fin_cases S <;> norm_num) (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ]) (by norm_num [Fin.sum_univ_succ])
    (fun S => by fin_cases S <;> norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num) (fun S => by fin_cases S <;> norm_num)
    (fun S hS U => by
      fin_cases S <;> fin_cases U <;> first |
        (norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ]; done) | exact absurd rfl hS)
  have h1 := hS 1
  fin_cases S <;> norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ] at h1

/-- `x 1 = x 0 ^ 2`, `F = (1, 2)`, `x = (1, 1)`, `w = (1, 0)`, `lam = 8/5`. -/
theorem G_le_of_lam_nonneg_without_hrF :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → Rel ex ey x →
    ∑ S, w S = 1 → (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) → (∀ ρ, 0 ≤ lam ρ) →
    G w x ≤ G w F := by
  intro h
  have h1 := h (Fin 2) (Fin 1) (fun _ => Fin 1) (fun _ => ![0, 1]) (fun _ _ => ![2, 0])
    ![1, 2] ![1, 1] ![1, 0] (fun _ => 8 / 5)
    (fun S => by fin_cases S <;> norm_num) (fun S => by fin_cases S <;> norm_num)
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ]) (by norm_num [Fin.sum_univ_succ])
    (fun S => by fin_cases S <;> norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num)
  have h2 : Real.log (1 / 5) < Real.log (1 / 2) := Real.log_lt_log (by norm_num) (by norm_num)
  norm_num [G, share, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1 h2
  linarith

/-- `x 1 = x 0 ^ 2`, `F = (1, 2)`, `x = (1, 1)`, `w = (1, 0)`, `lam = 8/5`. -/
theorem least_share_le_without_hrF :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → Rel ex ey x →
    ∑ S, w S = 1 → (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) → (∀ ρ, 0 ≤ lam ρ) →
    (∀ S, 0 ≤ w S) → (∀ S, w S ≠ 0 → ∀ U, share F S ≤ share F U) → (∃ S, ∀ U, share x S ≤ share F U) := by
  intro h
  obtain ⟨S, hS⟩ := h (Fin 2) (Fin 1) (fun _ => Fin 1) (fun _ => ![0, 1]) (fun _ _ => ![2, 0])
    ![1, 2] ![1, 1] ![1, 0] (fun _ => 8 / 5)
    (fun S => by fin_cases S <;> norm_num) (fun S => by fin_cases S <;> norm_num)
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ]) (by norm_num [Fin.sum_univ_succ])
    (fun S => by fin_cases S <;> norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num) (fun S => by fin_cases S <;> norm_num)
    (fun S hS U => by
      fin_cases S <;> fin_cases U <;> first |
        (norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ]; done) | exact absurd rfl hS)
  have h1 := hS 0
  fin_cases S <;> norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ] at h1

/-- `x 0 = x 1 + x 2`, `F = (2, 1, 1)`, `x = (1, 1, 1)`, `w = (0, 1/2, 1/2)`, `lam = 4/3`. -/
theorem G_le_of_lam_nonneg_without_hrx :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → Rel ex ey F →
    ∑ S, w S = 1 → (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) → (∀ ρ, 0 ≤ lam ρ) →
    G w x ≤ G w F := by
  intro h
  have h1 := h (Fin 3) (Fin 1) (fun _ => Fin 2) (fun _ => ![1, 0, 0]) (fun _ => ![![0, 1, 0], ![0, 0, 1]])
    ![2, 1, 1] ![1, 1, 1] ![0, 1 / 2, 1 / 2] (fun _ => 4 / 3)
    (fun S => by fin_cases S <;> norm_num) (fun S => by fin_cases S <;> norm_num)
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ]) (by norm_num [Fin.sum_univ_succ])
    (fun S => by fin_cases S <;> norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num)
  have h2 : Real.log (1 / 6) < Real.log (1 / 3) := Real.log_lt_log (by norm_num) (by norm_num)
  norm_num [G, share, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1 h2
  linarith

/-- `x 0 = x 1 + x 2`, `F = (2, 1, 1)`, `x = (1, 1, 1)`, `w = (0, 1/2, 1/2)`, `lam = 4/3`. -/
theorem least_share_le_without_hrx :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → Rel ex ey F →
    ∑ S, w S = 1 → (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) → (∀ ρ, 0 ≤ lam ρ) →
    (∀ S, 0 ≤ w S) → (∀ S, w S ≠ 0 → ∀ U, share F S ≤ share F U) → (∃ S, ∀ U, share x S ≤ share F U) := by
  intro h
  obtain ⟨S, hS⟩ := h (Fin 3) (Fin 1) (fun _ => Fin 2) (fun _ => ![1, 0, 0]) (fun _ => ![![0, 1, 0], ![0, 0, 1]])
    ![2, 1, 1] ![1, 1, 1] ![0, 1 / 2, 1 / 2] (fun _ => 4 / 3)
    (fun S => by fin_cases S <;> norm_num) (fun S => by fin_cases S <;> norm_num)
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ]) (by norm_num [Fin.sum_univ_succ])
    (fun S => by fin_cases S <;> norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num) (fun S => by fin_cases S <;> norm_num)
    (fun S hS U => by
      fin_cases S <;> fin_cases U <;> first |
        (norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ]; done) | exact absurd rfl hS)
  have h1 := hS 1
  fin_cases S <;> norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ] at h1

/-- `x 0 = x 1 ^ 2`, `F = (4, 2)`, `x = (1, 1)`, `w = (0, 9/5)`, `lam = 8/5`. -/
theorem G_le_of_lam_nonneg_without_hw :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → Rel ex ey F →
    Rel ex ey x → (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) → (∀ ρ, 0 ≤ lam ρ) →
    G w x ≤ G w F := by
  intro h
  have h1 := h (Fin 2) (Fin 1) (fun _ => Fin 1) (fun _ => ![1, 0]) (fun _ _ => ![0, 2])
    ![4, 2] ![1, 1] ![0, 9 / 5] (fun _ => 8 / 5)
    (fun S => by fin_cases S <;> norm_num) (fun S => by fin_cases S <;> norm_num)
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun S => by fin_cases S <;> norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num)
  have h2 : Real.log (1 / 5) < Real.log (1 / 2) := Real.log_lt_log (by norm_num) (by norm_num)
  norm_num [G, share, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1 h2
  linarith

/-- `x 0 = x 1 ^ 2`, `F = (4, 2)`, `x = (1, 1)`, `w = (0, 9/5)`, `lam = 8/5`. -/
theorem least_share_le_without_hw :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → Rel ex ey F →
    Rel ex ey x → (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) → (∀ ρ, 0 ≤ lam ρ) → (∀ S, 0 ≤ w S) →
    (∀ S, w S ≠ 0 → ∀ U, share F S ≤ share F U) → (∃ S, ∀ U, share x S ≤ share F U) := by
  intro h
  obtain ⟨S, hS⟩ := h (Fin 2) (Fin 1) (fun _ => Fin 1) (fun _ => ![1, 0]) (fun _ _ => ![0, 2])
    ![4, 2] ![1, 1] ![0, 9 / 5] (fun _ => 8 / 5)
    (fun S => by fin_cases S <;> norm_num) (fun S => by fin_cases S <;> norm_num)
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun S => by fin_cases S <;> norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num) (fun S => by fin_cases S <;> norm_num)
    (fun S hS U => by
      fin_cases S <;> fin_cases U <;> first |
        (norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ]; done) | exact absurd rfl hS)
  have h1 := hS 1
  fin_cases S <;> norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ] at h1

/-- No relation, `F = (1, 2)`, `x = (1, 1)`, `w = (1, 0)`. -/
theorem G_le_of_lam_nonneg_without_hbal :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → Rel ex ey F →
    Rel ex ey x → ∑ S, w S = 1 → (∀ ρ, 0 ≤ lam ρ) → G w x ≤ G w F := by
  intro h
  have h1 := h (Fin 2) (Fin 0) (fun _ => Fin 0) (fun ρ => ρ.elim0) (fun ρ => ρ.elim0)
    ![1, 2] ![1, 1] ![1, 0] (fun ρ => ρ.elim0)
    (fun S => by fin_cases S <;> norm_num) (fun S => by fin_cases S <;> norm_num) (fun ρ => ρ.elim0)
    (fun ρ => ρ.elim0) (by norm_num [Fin.sum_univ_succ])
    (fun ρ => ρ.elim0)
  have h2 : Real.log (1 / 5) < Real.log (1 / 2) := Real.log_lt_log (by norm_num) (by norm_num)
  norm_num [G, share, Fin.sum_univ_succ, Fin.prod_univ_succ, Work.log_one_div] at h1 h2
  linarith

/-- No relation, `F = (1, 2)`, `x = (1, 1)`, `w = (1, 0)`. -/
theorem least_share_le_without_hbal :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → Rel ex ey F →
    Rel ex ey x → ∑ S, w S = 1 → (∀ ρ, 0 ≤ lam ρ) → (∀ S, 0 ≤ w S) → (∀ S, w S ≠ 0 → ∀ U, share F S ≤ share F U) →
    (∃ S, ∀ U, share x S ≤ share F U) := by
  intro h
  obtain ⟨S, hS⟩ := h (Fin 2) (Fin 0) (fun _ => Fin 0) (fun ρ => ρ.elim0) (fun ρ => ρ.elim0)
    ![1, 2] ![1, 1] ![1, 0] (fun ρ => ρ.elim0)
    (fun S => by fin_cases S <;> norm_num) (fun S => by fin_cases S <;> norm_num) (fun ρ => ρ.elim0)
    (fun ρ => ρ.elim0) (by norm_num [Fin.sum_univ_succ])
    (fun ρ => ρ.elim0) (fun S => by fin_cases S <;> norm_num)
    (fun S hS U => by
      fin_cases S <;> fin_cases U <;> first |
        (norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ]; done) | exact absurd rfl hS)
  have h1 := hS 0
  fin_cases S <;> norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ] at h1

/-- `x 0 * x 2 = x 1 ^ 2 + x 1 ^ 2`, `F = (2, 1, 1)`, `x = (8, 6, 9)`, `w = (0, 3/2, -1/2)`, `lam = 4/3`. The least
share of `x` is `36/181`. -/
theorem least_share_le_without_hw0 :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → Rel ex ey F →
    Rel ex ey x → ∑ S, w S = 1 → (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) → (∀ ρ, 0 ≤ lam ρ) →
    (∀ S, w S ≠ 0 → ∀ U, share F S ≤ share F U) → (∃ S, ∀ U, share x S ≤ share F U) := by
  intro h
  obtain ⟨S, hS⟩ := h (Fin 3) (Fin 1) (fun _ => Fin 2) (fun _ => ![1, 0, 1]) (fun _ _ => ![0, 2, 0])
    ![2, 1, 1] ![8, 6, 9] ![0, 3 / 2, -1 / 2] (fun _ => 4 / 3)
    (fun S => by fin_cases S <;> norm_num) (fun S => by fin_cases S <;> norm_num)
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ]) (by norm_num [Fin.sum_univ_succ])
    (fun S => by fin_cases S <;> norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun _ => by norm_num)
    (fun S hS U => by
      fin_cases S <;> fin_cases U <;> first |
        (norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ]; done) | exact absurd rfl hS)
  have h1 := hS 1
  fin_cases S <;> norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ] at h1

/-- `x 1 = 1 + 1` and `x 1 ^ 7 = x 0 ^ 3 + x 2 ^ 3`, `F = (4, 2, 4)`, `x = (9/2, 2, u)` with `u ^ 3 = 295/8` and `3
≤ u ≤ 17/5`, `w = (0, 1, 0)`, `lam = (64/27, -16/27)`. -/
theorem least_share_le_without_hlam :
    ¬ ∀ (T R : Type) (J : R → Type) [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)] (ex : R → T → ℕ)
    (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ), (∀ S, 0 < F S) → (∀ S, 0 < x S) → Rel ex ey F →
    Rel ex ey x → ∑ S, w S = 1 → (∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) → (∀ S, 0 ≤ w S) →
    (∀ S, w S ≠ 0 → ∀ U, share F S ≤ share F U) → (∃ S, ∀ U, share x S ≤ share F U) := by
  intro h
  obtain ⟨u, hu, hu3⟩ := intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 17 / 5)
    (by fun_prop : ContinuousOn (fun u : ℝ => u ^ 3) (Set.Icc 3 (17 / 5)))
    (show (295 / 8 : ℝ) ∈ Set.Icc _ _ by norm_num)
  have hu1 : 3 ≤ u := hu.1
  have hu2 : u ≤ 17 / 5 := hu.2
  have hu3 : u ^ 3 = 295 / 8 := hu3
  obtain ⟨S, hS⟩ := h (Fin 3) (Fin 2) (fun _ => Fin 2) ![![0, 1, 0], ![0, 7, 0]]
    ![![![0, 0, 0], ![0, 0, 0]], ![![3, 0, 0], ![0, 0, 3]]]
    ![4, 2, 4] ![9 / 2, 2, u] ![0, 1, 0] ![64 / 27, -16 / 27]
    (fun S => by fin_cases S <;> norm_num)
    (fun S => by fin_cases S <;> norm_num; linarith)
    (fun ρ => by fin_cases ρ <;> norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun ρ => by fin_cases ρ <;> norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ, hu3])
    (by norm_num [Fin.sum_univ_succ])
    (fun S => by fin_cases S <;> norm_num [share, avec, theta, mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (fun S => by fin_cases S <;> norm_num)
    (fun S hS U => by
      fin_cases S <;> fin_cases U <;> first |
        (norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ]; done) | exact absurd rfl hS)
  have h1 := hS 1
  have h7 : u ^ 2 ≤ (17 / 5) ^ 2 := pow_le_pow_left₀ (by linarith) hu2 2
  have h9 : 3 ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu1 2
  have hd : 0 < (9 / 2) ^ 2 + (2 ^ 2 + u ^ 2) := by positivity
  fin_cases S <;> norm_num [share, Fin.sum_univ_succ, Fin.prod_univ_succ] at h1 hd h7 h9 <;> rw [div_le_iff₀ hd] at h1 <;> linarith

end DeficitIdentity.Hypotheses
