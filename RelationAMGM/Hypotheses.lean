import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import RelationAMGM.Proof

/-!
Which hypotheses are needed.

Part 1: weaker hypotheses that suffice. `0 ≤ theta` can replace `0 < theta` in every theorem; in `certified_bound` and
`share_bound` the hypothesis `hx` follows from `hm` and `hmx`; or, keeping `hx`, `0 ≤ m` can replace `0 < m`.
Part 2: `certified_bound` with any one of the other hypotheses removed is false (`halpha`, `hsum`, `hrel`, `hcw` are in
`Controls.lean`).
Part 3: `hx` is needed in `size_step`, `relation_step` and `log_bound`.
-/
namespace RelationAMGMHypotheses
open RelationAMGM

/-! ### Part 1: weaker hypotheses -/

section Weaker

variable {T R : Type*} {J : R → Type*} [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)]

/-- `relation_step` with `0 ≤ theta`. -/
theorem relation_step_weaker {J' : Type*} [Fintype J'] (x : T → ℝ) (ex : T → ℕ) (ey : J' → T → ℕ) (theta : J' → ℝ)
    (hx : ∀ S, 0 < x S) (htheta : ∀ j, 0 ≤ theta j) (htheta1 : ∑ j, theta j = 1)
    (hrel : ∑ j, mono (ey j) x ≤ mono ex x) :
    ∑ j, theta j * ((∑ S, (ey j S : ℝ) * Real.log (x S)) - Real.log (theta j))
      ≤ ∑ S, (ex S : ℝ) * Real.log (x S) :=
  RelationAMGM.Proof.relation_ineq x ex ey theta hx htheta htheta1 hrel

/-- `log_bound` with `0 ≤ theta`. -/
theorem log_bound_weaker (x c w : T → ℝ) (d : ℕ) (H : ℝ) (lam : R → ℝ) (theta : (ρ : R) → J ρ → ℝ)
    (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ)
    (hx : ∀ S, 0 < x S) (hc : ∀ S, 0 ≤ c S) (hcw : ∀ S, 0 < w S → 0 < c S)
    (hw : ∀ S, 0 ≤ w S) (hw1 : ∑ S, w S = 1) (hH : ∑ S, c S * x S ^ d ≤ H)
    (hlam : ∀ ρ, 0 ≤ lam ρ) (htheta : ∀ ρ j, 0 ≤ theta ρ j) (htheta1 : ∀ ρ, ∑ j, theta ρ j = 1)
    (hrel : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x) :
    logC c w lam theta + ∑ S, alpha d w lam theta ex ey S * Real.log (x S) ≤ Real.log H :=
  (RelationAMGM.Proof.log_ineq x c w d H lam theta ex ey hx hc hcw hw hw1 hH hlam htheta htheta1 hrel).2

/-- `certified_bound` without `hx`, and with `0 ≤ theta`. -/
theorem certified_bound_weaker (x c w : T → ℝ) (d : ℕ) (H m : ℝ) (lam : R → ℝ) (theta : (ρ : R) → J ρ → ℝ)
    (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ)
    (hc : ∀ S, 0 ≤ c S) (hcw : ∀ S, 0 < w S → 0 < c S)
    (hw : ∀ S, 0 ≤ w S) (hw1 : ∑ S, w S = 1) (hH : ∑ S, c S * x S ^ d ≤ H)
    (hlam : ∀ ρ, 0 ≤ lam ρ) (htheta : ∀ ρ j, 0 ≤ theta ρ j) (htheta1 : ∀ ρ, ∑ j, theta ρ j = 1)
    (hrel : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x)
    (halpha : ∀ S, 0 ≤ alpha d w lam theta ex ey S) (hsum : ∑ S, alpha d w lam theta ex ey S = d)
    (hm : 0 < m) (hmx : ∀ S, m ≤ x S) :
    Real.exp (logC c w lam theta) * m ^ d ≤ H :=
  RelationAMGM.Proof.certified_ineq x c w d H m lam theta ex ey (fun S => hm.trans_le (hmx S)) hc hcw hw hw1 hH hlam
    htheta htheta1 hrel halpha hsum hm hmx

/-- `certified_bound` with `0 ≤ m` and `0 ≤ theta`, keeping `hx`. -/
theorem certified_bound_nonneg (x c w : T → ℝ) (d : ℕ) (H m : ℝ) (lam : R → ℝ) (theta : (ρ : R) → J ρ → ℝ)
    (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ)
    (hx : ∀ S, 0 < x S) (hc : ∀ S, 0 ≤ c S) (hcw : ∀ S, 0 < w S → 0 < c S)
    (hw : ∀ S, 0 ≤ w S) (hw1 : ∑ S, w S = 1) (hH : ∑ S, c S * x S ^ d ≤ H)
    (hlam : ∀ ρ, 0 ≤ lam ρ) (htheta : ∀ ρ j, 0 ≤ theta ρ j) (htheta1 : ∀ ρ, ∑ j, theta ρ j = 1)
    (hrel : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x)
    (halpha : ∀ S, 0 ≤ alpha d w lam theta ex ey S) (hsum : ∑ S, alpha d w lam theta ex ey S = d)
    (hm : 0 ≤ m) (hmx : ∀ S, m ≤ x S) :
    Real.exp (logC c w lam theta) * m ^ d ≤ H := by
  rcases hm.eq_or_lt with h | h
  · obtain ⟨h0, h1⟩ :=
      RelationAMGM.Proof.log_ineq x c w d H lam theta ex ey hx hc hcw hw hw1 hH hlam htheta htheta1 hrel
    rcases Nat.eq_zero_or_pos d with hd | hd
    · have h2 : ∀ S, alpha d w lam theta ex ey S = 0 := by
        rw [hd, Nat.cast_zero] at hsum
        intro S
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun S _ => hd ▸ halpha S).mp hsum S (Finset.mem_univ S)
        rw [hd]
        exact h3
      simp only [h2, zero_mul, Finset.sum_const_zero, add_zero] at h1
      rw [hd, pow_zero, mul_one]
      exact (Real.le_log_iff_exp_le h0).mp h1
    · rw [← h, zero_pow hd.ne', mul_zero]
      exact h0.le
  · exact RelationAMGM.Proof.certified_ineq x c w d H m lam theta ex ey hx hc hcw hw hw1 hH hlam htheta htheta1 hrel
      halpha hsum h hmx

/-- `share_bound` without `hx`, and with `0 ≤ theta`. -/
theorem share_bound_weaker (x w : T → ℝ) (m : ℝ) (lam : R → ℝ) (theta : (ρ : R) → J ρ → ℝ)
    (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ)
    (hw : ∀ S, 0 ≤ w S) (hw1 : ∑ S, w S = 1)
    (hlam : ∀ ρ, 0 ≤ lam ρ) (htheta : ∀ ρ j, 0 ≤ theta ρ j) (htheta1 : ∀ ρ, ∑ j, theta ρ j = 1)
    (hrel : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x)
    (halpha : ∀ S, 0 ≤ alpha 2 w lam theta ex ey S) (hsum : ∑ S, alpha 2 w lam theta ex ey S = 2)
    (hm : 0 < m) (hmx : ∀ S, m ≤ x S) :
    m ^ 2 / ∑ S, x S ^ 2 ≤ Real.exp (- logC (fun _ => 1) w lam theta) :=
  RelationAMGM.Proof.share_ineq x w m lam theta ex ey (fun S => hm.trans_le (hmx S)) hw hw1 hlam htheta htheta1 hrel
    halpha hsum hm hmx

/-- `share_bound` with `0 ≤ m` and `0 ≤ theta`, keeping `hx`. -/
theorem share_bound_nonneg (x w : T → ℝ) (m : ℝ) (lam : R → ℝ) (theta : (ρ : R) → J ρ → ℝ)
    (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ)
    (hx : ∀ S, 0 < x S) (hw : ∀ S, 0 ≤ w S) (hw1 : ∑ S, w S = 1)
    (hlam : ∀ ρ, 0 ≤ lam ρ) (htheta : ∀ ρ j, 0 ≤ theta ρ j) (htheta1 : ∀ ρ, ∑ j, theta ρ j = 1)
    (hrel : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x)
    (halpha : ∀ S, 0 ≤ alpha 2 w lam theta ex ey S) (hsum : ∑ S, alpha 2 w lam theta ex ey S = 2)
    (hm : 0 ≤ m) (hmx : ∀ S, m ≤ x S) :
    m ^ 2 / ∑ S, x S ^ 2 ≤ Real.exp (- logC (fun _ => 1) w lam theta) := by
  rcases hm.eq_or_lt with h | h
  · rw [← h]
    simpa using (Real.exp_pos _).le
  · exact RelationAMGM.Proof.share_ineq x w m lam theta ex ey hx hw hw1 hlam htheta htheta1 hrel halpha hsum h hmx

end Weaker

/-! ### Part 2: `certified_bound` with one hypothesis removed -/

/-- Without `hc`: `c = (1, -1)`, `w = (1, 0)`, `x = (1, 1)`, `H = 0`, `C = 1`. -/
theorem needs_hc : ¬ ∀ (x c w : Fin 2 → ℝ) (d : ℕ) (H m : ℝ) (lam : Fin 0 → ℝ)
    (theta : Fin 0 → Fin 1 → ℝ) (ex : Fin 0 → Fin 2 → ℕ) (ey : Fin 0 → Fin 1 → Fin 2 → ℕ)
    (_ : ∀ S, 0 < x S) (_ : ∀ S, 0 < w S → 0 < c S) (_ : ∀ S, 0 ≤ w S) (_ : ∑ S, w S = 1)
    (_ : ∑ S, c S * x S ^ d ≤ H) (_ : ∀ ρ, 0 ≤ lam ρ) (_ : ∀ ρ j, 0 < theta ρ j) (_ : ∀ ρ, ∑ j, theta ρ j = 1)
    (_ : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x) (_ : ∀ S, 0 ≤ alpha (J := fun _ => Fin 1) d w lam theta ex ey S)
    (_ : ∑ S, alpha (J := fun _ => Fin 1) d w lam theta ex ey S = d) (_ : 0 < m) (_ : ∀ S, m ≤ x S),
    Real.exp (logC (J := fun _ => Fin 1) c w lam theta) * m ^ d ≤ H := by
  intro h
  have h1 := h (fun _ => 1) ![1, -1] ![1, 0] 1 0 1 (fun _ => 0) (fun _ _ => 1) (fun _ _ => 0) (fun _ _ _ => 0)
    (by intro S; fin_cases S <;> norm_num)
    (by intro S; fin_cases S <;> norm_num)
    (by intro S; fin_cases S <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
    (by norm_num [Fin.sum_univ_succ])
    (fun ρ => ρ.elim0)
    (fun ρ => ρ.elim0)
    (fun ρ => ρ.elim0)
    (fun ρ => ρ.elim0)
    (by intro S; fin_cases S <;> norm_num [alpha, Fin.sum_univ_succ])
    (by norm_num [alpha, Fin.sum_univ_succ])
    (by norm_num)
    (by intro S; fin_cases S <;> norm_num)
  norm_num [logC, Fin.sum_univ_succ] at h1

/-- Without `hw`: `w = (2, -1)`, `c = (1, 1/16)`, `x = (1, 1)`, the relation `x 1 ≤ x 0` with `lam = 1`; `C = 4 > 17/16 = H`. -/
theorem needs_hw : ¬ ∀ (x c w : Fin 2 → ℝ) (d : ℕ) (H m : ℝ) (lam : Fin 1 → ℝ)
    (theta : Fin 1 → Fin 1 → ℝ) (ex : Fin 1 → Fin 2 → ℕ) (ey : Fin 1 → Fin 1 → Fin 2 → ℕ)
    (_ : ∀ S, 0 < x S) (_ : ∀ S, 0 ≤ c S) (_ : ∀ S, 0 < w S → 0 < c S) (_ : ∑ S, w S = 1)
    (_ : ∑ S, c S * x S ^ d ≤ H) (_ : ∀ ρ, 0 ≤ lam ρ) (_ : ∀ ρ j, 0 < theta ρ j) (_ : ∀ ρ, ∑ j, theta ρ j = 1)
    (_ : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x) (_ : ∀ S, 0 ≤ alpha (J := fun _ => Fin 1) d w lam theta ex ey S)
    (_ : ∑ S, alpha (J := fun _ => Fin 1) d w lam theta ex ey S = d) (_ : 0 < m) (_ : ∀ S, m ≤ x S),
    Real.exp (logC (J := fun _ => Fin 1) c w lam theta) * m ^ d ≤ H := by
  intro h
  have h1 := h (fun _ => 1) ![1, 1 / 16] ![2, -1] 1 (17 / 16) 1 (fun _ => 1) (fun _ _ => 1) (fun _ => ![1, 0])
    (fun _ _ => ![0, 1])
    (by intro S; fin_cases S <;> norm_num)
    (by intro S; fin_cases S <;> norm_num)
    (by intro S; fin_cases S <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
    (by norm_num [Fin.sum_univ_succ])
    (by intro ρ; fin_cases ρ; norm_num)
    (by intro ρ j; fin_cases ρ; fin_cases j; norm_num)
    (by intro ρ; fin_cases ρ; norm_num [Fin.sum_univ_succ])
    (by intro ρ; fin_cases ρ; norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (by intro S; fin_cases S <;> norm_num [alpha, Fin.sum_univ_succ])
    (by norm_num [alpha, Fin.sum_univ_succ])
    (by norm_num)
    (by intro S; fin_cases S <;> norm_num)
  have h2 : logC (T := Fin 2) (R := Fin 1) (J := fun _ => Fin 1) ![1, 1 / 16] ![2, -1] (fun _ => 1) (fun _ _ => 1)
      = Real.log 4 := by
    have h3 : Real.log 16 = 2 * Real.log 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    simp [logC, Fin.sum_univ_succ, Real.log_div, h3, h4]
    ring
  rw [h2, Real.exp_log (by norm_num)] at h1
  norm_num at h1

/-- Without `hw1`: `w = 0`, `c = 0`, `x = 1`, `H = 0`, the relation `x 0 ≤ 1` with `lam = 1`; `C = 1`. -/
theorem needs_hw1 : ¬ ∀ (x c w : Fin 1 → ℝ) (d : ℕ) (H m : ℝ) (lam : Fin 1 → ℝ)
    (theta : Fin 1 → Fin 1 → ℝ) (ex : Fin 1 → Fin 1 → ℕ) (ey : Fin 1 → Fin 1 → Fin 1 → ℕ)
    (_ : ∀ S, 0 < x S) (_ : ∀ S, 0 ≤ c S) (_ : ∀ S, 0 < w S → 0 < c S) (_ : ∀ S, 0 ≤ w S)
    (_ : ∑ S, c S * x S ^ d ≤ H) (_ : ∀ ρ, 0 ≤ lam ρ) (_ : ∀ ρ j, 0 < theta ρ j) (_ : ∀ ρ, ∑ j, theta ρ j = 1)
    (_ : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x) (_ : ∀ S, 0 ≤ alpha (J := fun _ => Fin 1) d w lam theta ex ey S)
    (_ : ∑ S, alpha (J := fun _ => Fin 1) d w lam theta ex ey S = d) (_ : 0 < m) (_ : ∀ S, m ≤ x S),
    Real.exp (logC (J := fun _ => Fin 1) c w lam theta) * m ^ d ≤ H := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 0) (fun _ => 0) 1 0 1 (fun _ => 1) (fun _ _ => 1) (fun _ _ => 0) (fun _ _ _ => 1)
    (by intro S; fin_cases S; norm_num)
    (by intro S; fin_cases S; norm_num)
    (by intro S; fin_cases S; norm_num)
    (by intro S; fin_cases S; norm_num)
    (by norm_num [Fin.sum_univ_succ])
    (by intro ρ; fin_cases ρ; norm_num)
    (by intro ρ j; fin_cases ρ; fin_cases j; norm_num)
    (by intro ρ; fin_cases ρ; norm_num [Fin.sum_univ_succ])
    (by intro ρ; fin_cases ρ; norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (by intro S; fin_cases S; norm_num [alpha, Fin.sum_univ_succ])
    (by norm_num [alpha, Fin.sum_univ_succ])
    (by norm_num)
    (by intro S; fin_cases S; norm_num)
  norm_num [logC, Fin.sum_univ_succ] at h1

/-- Without `hH`. -/
theorem needs_hH : ¬ ∀ (x c w : Fin 1 → ℝ) (d : ℕ) (H m : ℝ) (lam : Fin 0 → ℝ)
    (theta : Fin 0 → Fin 1 → ℝ) (ex : Fin 0 → Fin 1 → ℕ) (ey : Fin 0 → Fin 1 → Fin 1 → ℕ)
    (_ : ∀ S, 0 < x S) (_ : ∀ S, 0 ≤ c S) (_ : ∀ S, 0 < w S → 0 < c S) (_ : ∀ S, 0 ≤ w S) (_ : ∑ S, w S = 1)
    (_ : ∀ ρ, 0 ≤ lam ρ) (_ : ∀ ρ j, 0 < theta ρ j) (_ : ∀ ρ, ∑ j, theta ρ j = 1)
    (_ : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x) (_ : ∀ S, 0 ≤ alpha (J := fun _ => Fin 1) d w lam theta ex ey S)
    (_ : ∑ S, alpha (J := fun _ => Fin 1) d w lam theta ex ey S = d) (_ : 0 < m) (_ : ∀ S, m ≤ x S),
    Real.exp (logC (J := fun _ => Fin 1) c w lam theta) * m ^ d ≤ H := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 1) (fun _ => 1) 1 0 1 (fun _ => 0) (fun _ _ => 1) (fun _ _ => 0) (fun _ _ _ => 0)
    (by intro S; fin_cases S; norm_num)
    (by intro S; fin_cases S; norm_num)
    (by intro S; fin_cases S; norm_num)
    (by intro S; fin_cases S; norm_num)
    (by norm_num [Fin.sum_univ_succ])
    (fun ρ => ρ.elim0)
    (fun ρ => ρ.elim0)
    (fun ρ => ρ.elim0)
    (fun ρ => ρ.elim0)
    (by intro S; fin_cases S; norm_num [alpha, Fin.sum_univ_succ])
    (by norm_num [alpha, Fin.sum_univ_succ])
    (by norm_num)
    (by intro S; fin_cases S; norm_num)
  norm_num [logC, Fin.sum_univ_succ] at h1

/-- Without `hlam`: control 1 with a second relation `2 * x 1 ^ 2 ≤ x 0 ^ 2` of multiplier `-1/3`, which makes `alpha = (0, 1/6, 5/6)`;
`C = 3 * 2 ^ (2/3) > 4 = H`. -/
theorem needs_hlam : ¬ ∀ (x c w : Fin 3 → ℝ) (d : ℕ) (H m : ℝ) (lam : Fin 2 → ℝ)
    (theta : Fin 2 → Fin 2 → ℝ) (ex : Fin 2 → Fin 3 → ℕ) (ey : Fin 2 → Fin 2 → Fin 3 → ℕ)
    (_ : ∀ S, 0 < x S) (_ : ∀ S, 0 ≤ c S) (_ : ∀ S, 0 < w S → 0 < c S) (_ : ∀ S, 0 ≤ w S) (_ : ∑ S, w S = 1)
    (_ : ∑ S, c S * x S ^ d ≤ H) (_ : ∀ ρ j, 0 < theta ρ j) (_ : ∀ ρ, ∑ j, theta ρ j = 1)
    (_ : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x) (_ : ∀ S, 0 ≤ alpha (J := fun _ => Fin 2) d w lam theta ex ey S)
    (_ : ∑ S, alpha (J := fun _ => Fin 2) d w lam theta ex ey S = d) (_ : 0 < m) (_ : ∀ S, m ≤ x S),
    Real.exp (logC (J := fun _ => Fin 2) c w lam theta) * m ^ d ≤ H := by
  intro h
  have h1 := h ![2, 1, 1] (fun _ => 1) (fun _ => 1 / 3) 1 4 1 ![1, -1 / 3] (fun _ _ => 1 / 2) ![![1, 0, 0], ![2, 0, 0]]
    ![![![0, 1, 0], ![0, 0, 1]], ![![0, 2, 0], ![0, 2, 0]]]
    (by intro S; fin_cases S <;> norm_num)
    (by intro S; fin_cases S <;> norm_num)
    (by intro S; fin_cases S <;> norm_num)
    (by intro S; fin_cases S <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
    (by norm_num [Fin.sum_univ_succ])
    (by intro ρ j; fin_cases ρ <;> fin_cases j <;> norm_num)
    (by intro ρ; fin_cases ρ <;> norm_num [Fin.sum_univ_succ])
    (by intro ρ; fin_cases ρ <;> norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (by intro S; fin_cases S <;> norm_num [alpha, Fin.sum_univ_succ])
    (by norm_num [alpha, Fin.sum_univ_succ])
    (by norm_num)
    (by intro S; fin_cases S <;> norm_num)
  have h2 : logC (T := Fin 3) (R := Fin 2) (J := fun _ => Fin 2) (fun _ => 1) (fun _ => 1 / 3) ![1, -1 / 3]
      (fun _ _ => 1 / 2) = Real.log 3 + 2 / 3 * Real.log 2 := by
    simp [logC, Fin.sum_univ_succ]
    ring
  have h3 : 4 * Real.log 2 < 3 * Real.log 3 := by
    have h4 := Real.log_lt_log (by norm_num) (show (2 : ℝ) ^ 4 < 3 ^ 3 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h4
    exact_mod_cast h4
  have h5 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h2, one_pow, mul_one, ← Real.le_log_iff_exp_le (by norm_num), h5] at h1
  linarith

/-- `htheta` cannot be dropped altogether (`0 ≤ theta` is enough, see above): control 1 with a second relation
`x 0 * x 1 + x 1 ^ 2 ≤ x 0 ^ 2`, `theta = (8, -7)`, multiplier `1/9`, which makes `alpha = (0, 1/6, 5/6)`; `C > 4 = H`. -/
theorem needs_htheta : ¬ ∀ (x c w : Fin 3 → ℝ) (d : ℕ) (H m : ℝ) (lam : Fin 2 → ℝ)
    (theta : Fin 2 → Fin 2 → ℝ) (ex : Fin 2 → Fin 3 → ℕ) (ey : Fin 2 → Fin 2 → Fin 3 → ℕ)
    (_ : ∀ S, 0 < x S) (_ : ∀ S, 0 ≤ c S) (_ : ∀ S, 0 < w S → 0 < c S) (_ : ∀ S, 0 ≤ w S) (_ : ∑ S, w S = 1)
    (_ : ∑ S, c S * x S ^ d ≤ H) (_ : ∀ ρ, 0 ≤ lam ρ) (_ : ∀ ρ, ∑ j, theta ρ j = 1)
    (_ : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x) (_ : ∀ S, 0 ≤ alpha (J := fun _ => Fin 2) d w lam theta ex ey S)
    (_ : ∑ S, alpha (J := fun _ => Fin 2) d w lam theta ex ey S = d) (_ : 0 < m) (_ : ∀ S, m ≤ x S),
    Real.exp (logC (J := fun _ => Fin 2) c w lam theta) * m ^ d ≤ H := by
  intro h
  have h1 := h ![2, 1, 1] (fun _ => 1) (fun _ => 1 / 3) 1 4 1 ![1, 1 / 9] ![![1 / 2, 1 / 2], ![8, -7]] ![![1, 0, 0], ![2, 0, 0]]
    ![![![0, 1, 0], ![0, 0, 1]], ![![1, 1, 0], ![0, 2, 0]]]
    (by intro S; fin_cases S <;> norm_num)
    (by intro S; fin_cases S <;> norm_num)
    (by intro S; fin_cases S <;> norm_num)
    (by intro S; fin_cases S <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
    (by norm_num [Fin.sum_univ_succ])
    (by intro ρ; fin_cases ρ <;> norm_num)
    (by intro ρ; fin_cases ρ <;> norm_num [Fin.sum_univ_succ])
    (by intro ρ; fin_cases ρ <;> norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (by intro S; fin_cases S <;> norm_num [alpha, Fin.sum_univ_succ])
    (by norm_num [alpha, Fin.sum_univ_succ])
    (by norm_num)
    (by intro S; fin_cases S <;> norm_num)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h2 : logC (T := Fin 3) (R := Fin 2) (J := fun _ => Fin 2) (fun _ => 1) (fun _ => 1 / 3) ![1, 1 / 9]
      ![![1 / 2, 1 / 2], ![8, -7]] = Real.log 3 + Real.log 2 - 1 / 9 * (24 * Real.log 2 - 7 * Real.log 7) := by
    simp [logC, Fin.sum_univ_succ, h8]
    ring
  have h3 : 33 * Real.log 2 < 9 * Real.log 3 + 7 * Real.log 7 := by
    have h4 := Real.log_lt_log (by norm_num) (show (2 : ℝ) ^ 33 < 3 ^ 9 * 7 ^ 7 by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow] at h4
    exact_mod_cast h4
  have h5 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h2, one_pow, mul_one, ← Real.le_log_iff_exp_le (by norm_num), h5] at h1
  linarith

/-- Without `htheta1`: `x = 1`, the relation `1 ≤ 1` with `theta = 1/2`, `lam = 2`; `C = 2 > 1 = H`. -/
theorem needs_htheta1 : ¬ ∀ (x c w : Fin 1 → ℝ) (d : ℕ) (H m : ℝ) (lam : Fin 1 → ℝ)
    (theta : Fin 1 → Fin 1 → ℝ) (ex : Fin 1 → Fin 1 → ℕ) (ey : Fin 1 → Fin 1 → Fin 1 → ℕ)
    (_ : ∀ S, 0 < x S) (_ : ∀ S, 0 ≤ c S) (_ : ∀ S, 0 < w S → 0 < c S) (_ : ∀ S, 0 ≤ w S) (_ : ∑ S, w S = 1)
    (_ : ∑ S, c S * x S ^ d ≤ H) (_ : ∀ ρ, 0 ≤ lam ρ) (_ : ∀ ρ j, 0 < theta ρ j)
    (_ : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x) (_ : ∀ S, 0 ≤ alpha (J := fun _ => Fin 1) d w lam theta ex ey S)
    (_ : ∑ S, alpha (J := fun _ => Fin 1) d w lam theta ex ey S = d) (_ : 0 < m) (_ : ∀ S, m ≤ x S),
    Real.exp (logC (J := fun _ => Fin 1) c w lam theta) * m ^ d ≤ H := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 1) (fun _ => 1) 1 1 1 (fun _ => 2) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ _ => 0)
    (by intro S; fin_cases S; norm_num)
    (by intro S; fin_cases S; norm_num)
    (by intro S; fin_cases S; norm_num)
    (by intro S; fin_cases S; norm_num)
    (by norm_num [Fin.sum_univ_succ])
    (by norm_num [Fin.sum_univ_succ])
    (by intro ρ; fin_cases ρ; norm_num)
    (by intro ρ j; fin_cases ρ; fin_cases j; norm_num)
    (by intro ρ; fin_cases ρ; norm_num [mono, Fin.sum_univ_succ, Fin.prod_univ_succ])
    (by intro S; fin_cases S; norm_num [alpha, Fin.sum_univ_succ])
    (by norm_num [alpha, Fin.sum_univ_succ])
    (by norm_num)
    (by intro S; fin_cases S; norm_num)
  have h2 : logC (T := Fin 1) (R := Fin 1) (J := fun _ => Fin 1) (fun _ => 1) (fun _ => 1) (fun _ => 2)
      (fun _ _ => 1 / 2) = Real.log 2 := by
    simp [logC]
  rw [h2, Real.exp_log (by norm_num)] at h1
  norm_num at h1

/-- `hm` cannot be dropped altogether (`0 ≤ m` is enough, see above): `m = -2`, `d = 2`, `x = 1`, `H = 1`. -/
theorem needs_hm : ¬ ∀ (x c w : Fin 1 → ℝ) (d : ℕ) (H m : ℝ) (lam : Fin 0 → ℝ)
    (theta : Fin 0 → Fin 1 → ℝ) (ex : Fin 0 → Fin 1 → ℕ) (ey : Fin 0 → Fin 1 → Fin 1 → ℕ)
    (_ : ∀ S, 0 < x S) (_ : ∀ S, 0 ≤ c S) (_ : ∀ S, 0 < w S → 0 < c S) (_ : ∀ S, 0 ≤ w S) (_ : ∑ S, w S = 1)
    (_ : ∑ S, c S * x S ^ d ≤ H) (_ : ∀ ρ, 0 ≤ lam ρ) (_ : ∀ ρ j, 0 < theta ρ j) (_ : ∀ ρ, ∑ j, theta ρ j = 1)
    (_ : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x) (_ : ∀ S, 0 ≤ alpha (J := fun _ => Fin 1) d w lam theta ex ey S)
    (_ : ∑ S, alpha (J := fun _ => Fin 1) d w lam theta ex ey S = d) (_ : ∀ S, m ≤ x S),
    Real.exp (logC (J := fun _ => Fin 1) c w lam theta) * m ^ d ≤ H := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 1) (fun _ => 1) 2 1 (-2) (fun _ => 0) (fun _ _ => 1) (fun _ _ => 0) (fun _ _ _ => 0)
    (by intro S; fin_cases S; norm_num)
    (by intro S; fin_cases S; norm_num)
    (by intro S; fin_cases S; norm_num)
    (by intro S; fin_cases S; norm_num)
    (by norm_num [Fin.sum_univ_succ])
    (by norm_num [Fin.sum_univ_succ])
    (fun ρ => ρ.elim0)
    (fun ρ => ρ.elim0)
    (fun ρ => ρ.elim0)
    (fun ρ => ρ.elim0)
    (by intro S; fin_cases S; norm_num [alpha, Fin.sum_univ_succ])
    (by norm_num [alpha, Fin.sum_univ_succ])
    (by intro S; fin_cases S; norm_num)
  norm_num [logC, Fin.sum_univ_succ] at h1

/-- Without `hmx`: `m = 2`, `x = 1`, `H = 1`. -/
theorem needs_hmx : ¬ ∀ (x c w : Fin 1 → ℝ) (d : ℕ) (H m : ℝ) (lam : Fin 0 → ℝ)
    (theta : Fin 0 → Fin 1 → ℝ) (ex : Fin 0 → Fin 1 → ℕ) (ey : Fin 0 → Fin 1 → Fin 1 → ℕ)
    (_ : ∀ S, 0 < x S) (_ : ∀ S, 0 ≤ c S) (_ : ∀ S, 0 < w S → 0 < c S) (_ : ∀ S, 0 ≤ w S) (_ : ∑ S, w S = 1)
    (_ : ∑ S, c S * x S ^ d ≤ H) (_ : ∀ ρ, 0 ≤ lam ρ) (_ : ∀ ρ j, 0 < theta ρ j) (_ : ∀ ρ, ∑ j, theta ρ j = 1)
    (_ : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x) (_ : ∀ S, 0 ≤ alpha (J := fun _ => Fin 1) d w lam theta ex ey S)
    (_ : ∑ S, alpha (J := fun _ => Fin 1) d w lam theta ex ey S = d) (_ : 0 < m),
    Real.exp (logC (J := fun _ => Fin 1) c w lam theta) * m ^ d ≤ H := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 1) (fun _ => 1) 1 1 2 (fun _ => 0) (fun _ _ => 1) (fun _ _ => 0) (fun _ _ _ => 0)
    (by intro S; fin_cases S; norm_num)
    (by intro S; fin_cases S; norm_num)
    (by intro S; fin_cases S; norm_num)
    (by intro S; fin_cases S; norm_num)
    (by norm_num [Fin.sum_univ_succ])
    (by norm_num [Fin.sum_univ_succ])
    (fun ρ => ρ.elim0)
    (fun ρ => ρ.elim0)
    (fun ρ => ρ.elim0)
    (fun ρ => ρ.elim0)
    (by intro S; fin_cases S; norm_num [alpha, Fin.sum_univ_succ])
    (by norm_num [alpha, Fin.sum_univ_succ])
    (by norm_num)
  norm_num [logC, Fin.sum_univ_succ] at h1

/-! ### Part 3: `hx` in the three steps, where `m` does not appear -/

/-- `size_step` without `hx`: `x = 0`, `H = 1/2`. -/
theorem size_step_needs_hx : ¬ ∀ (x c w : Fin 1 → ℝ) (d : ℕ) (H : ℝ)
    (_ : ∀ S, 0 ≤ c S) (_ : ∀ S, 0 < w S → 0 < c S) (_ : ∀ S, 0 ≤ w S) (_ : ∑ S, w S = 1)
    (_ : ∑ S, c S * x S ^ d ≤ H),
    ∑ S, w S * Real.log (c S / w S) + (d : ℝ) * ∑ S, w S * Real.log (x S) ≤ Real.log H := by
  intro h
  have h1 := h (fun _ => 0) (fun _ => 1) (fun _ => 1) 1 (1 / 2) (fun _ => zero_le_one) (fun _ _ => one_pos)
    (fun _ => zero_le_one) (by norm_num) (by norm_num)
  have h2 : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  norm_num at h1 h2
  linarith

/-- `relation_step` without `hx`: the relation `x 1 ≤ x 0` at `x = (1/2, 0)`. -/
theorem relation_step_needs_hx : ¬ ∀ (x : Fin 2 → ℝ) (ex : Fin 2 → ℕ) (ey : Fin 1 → Fin 2 → ℕ) (theta : Fin 1 → ℝ)
    (_ : ∀ j, 0 < theta j) (_ : ∑ j, theta j = 1) (_ : ∑ j, mono (ey j) x ≤ mono ex x),
    ∑ j, theta j * ((∑ S, (ey j S : ℝ) * Real.log (x S)) - Real.log (theta j))
      ≤ ∑ S, (ex S : ℝ) * Real.log (x S) := by
  intro h
  have h1 := h ![1 / 2, 0] ![1, 0] (fun _ => ![0, 1]) (fun _ => 1) (fun _ => one_pos) (by norm_num)
    (by norm_num [mono, Fin.prod_univ_succ])
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp [Fin.sum_univ_succ] at h1
  linarith

/-- `log_bound` without `hx`: no relation, `x = 0`, `H = 1/2`. -/
theorem log_bound_needs_hx : ¬ ∀ (x c w : Fin 1 → ℝ) (d : ℕ) (H : ℝ) (lam : Fin 0 → ℝ) (theta : Fin 0 → Fin 1 → ℝ)
    (ex : Fin 0 → Fin 1 → ℕ) (ey : Fin 0 → Fin 1 → Fin 1 → ℕ)
    (_ : ∀ S, 0 ≤ c S) (_ : ∀ S, 0 < w S → 0 < c S) (_ : ∀ S, 0 ≤ w S) (_ : ∑ S, w S = 1)
    (_ : ∑ S, c S * x S ^ d ≤ H) (_ : ∀ ρ, 0 ≤ lam ρ) (_ : ∀ ρ j, 0 < theta ρ j) (_ : ∀ ρ, ∑ j, theta ρ j = 1)
    (_ : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x),
    logC (J := fun _ => Fin 1) c w lam theta +
      ∑ S, alpha (J := fun _ => Fin 1) d w lam theta ex ey S * Real.log (x S) ≤ Real.log H := by
  intro h
  have h1 := h (fun _ => 0) (fun _ => 1) (fun _ => 1) 1 (1 / 2) (fun _ => 0) (fun _ _ => 1) (fun _ _ => 0)
    (fun _ _ _ => 0) (fun _ => zero_le_one) (fun _ _ => one_pos)
    (fun _ => zero_le_one) (by norm_num) (by norm_num) (fun ρ => ρ.elim0) (fun ρ => ρ.elim0) (fun ρ => ρ.elim0)
    (fun ρ => ρ.elim0)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp [logC] at h1
  linarith

end RelationAMGMHypotheses
