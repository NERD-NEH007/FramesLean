import CenteredTwoRow.Proof

/-!
Hypotheses of the pinned theorems that are not needed, each with a proof that does without them, and the values of `n`
at which the remaining bounds on `n` are needed.
-/
namespace CenteredTwoRow.Hypotheses
open Matrix Real CenteredTwoRow.Pf

variable {n : ℕ}

/-- `least_regFrame` holds for `n ≥ 2`. -/
theorem least_regFrame_two_le (hn : 2 ≤ n) : regFrame n ∈ parseval ℝ 2 n ∧ least (regFrame n) = nu n :=
  ⟨regFrame_parseval hn, regFrame_least hn⟩

/-- `least_regFrame` fails for `n < 2`. -/
theorem regFrame_not_parseval (hn : n < 2) : regFrame n ∉ parseval ℝ 2 n := fun h =>
  absurd (two_le_of_parseval _ h) (by omega)

/-- `eq_regular_of_least_eq_nu` without `3 ≤ n`. -/
theorem eq_regular_all (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F ∈ parseval ℝ 2 n) (hL : least F = nu n) :
    ∃ (R : Matrix (Fin 2) (Fin 2) ℝ) (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℝ),
      R * Rᵀ = 1 ∧ IsSigning ε ∧ ∀ i k, F i k = ε k * (R * regFrame n) i (σ k) :=
  equality_case F hF hL

theorem centered_zero : centered 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun F hF => absurd (two_le_of_parseval F hF.1) (by omega)

theorem centered_one : centered 1 = ∅ :=
  Set.eq_empty_of_forall_notMem fun F hF => absurd (two_le_of_parseval F hF.1) (by omega)

theorem centered_two : centered 2 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun F hF => ?_
  obtain ⟨hP, h0, h1⟩ := (centered_iff F).1 hF
  obtain ⟨a, b, c⟩ := (parseval_iff F).1 hP
  rw [Fin.sum_univ_two] at h0 h1 a b c
  have e0 : F 0 1 = -F 0 0 := by linarith
  have e1 : F 1 1 = -F 1 0 := by linarith
  rw [e0] at a b
  rw [e1] at b c
  have h : F 0 0 * F 1 0 = 0 := by linarith
  rcases mul_eq_zero.1 h with h | h
  · rw [h] at a; norm_num at a
  · rw [h] at c; norm_num at c

/-- `signing_iff` for every `n ≥ 1`. -/
theorem signing_iff_pos (hn : 1 ≤ n) :
    (∃ F ∈ centered n, least F = nu n) ↔ ∃ ε : Fin n → ℝ, IsSigning ε ∧ SignedSumZero n ε := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    constructor
    · rintro ⟨F, hF, -⟩
      rw [centered_one] at hF
      exact absurd hF (Set.notMem_empty F)
    · rintro ⟨ε, hε, h0⟩
      exact absurd h0 (no_signing (a := 0) rfl ε hε)
  · exact attained_iff_signing h

/-- At `n = 0` the empty sum is zero and there is no frame. -/
theorem signing_iff_zero_false :
    ¬ ((∃ F ∈ centered 0, least F = nu 0) ↔ ∃ ε : Fin 0 → ℝ, IsSigning ε ∧ SignedSumZero 0 ε) := by
  intro h
  obtain ⟨F, hF, -⟩ := h.2 ⟨fun _ => 1, fun _ => Or.inl rfl, by simp [SignedSumZero]⟩
  rw [centered_zero] at hF
  exact Set.notMem_empty F hF

/-- `power_of_two_law` for every `n ≥ 1`. -/
theorem power_of_two_law_pos (hn : 1 ≤ n) : (∃ F ∈ centered n, least F = nu n) ↔ ¬ ∃ a : ℕ, n = 2 ^ a := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    constructor
    · rintro ⟨F, hF, -⟩
      rw [centered_one] at hF
      exact absurd hF (Set.notMem_empty F)
    · exact fun h => absurd ⟨0, rfl⟩ h
  · exact law h

/-- At `n = 0` the law fails: `0` is not a power of two and there is no frame. -/
theorem power_of_two_law_zero_false : ¬ ((∃ F ∈ centered 0, least F = nu 0) ↔ ¬ ∃ a : ℕ, 0 = 2 ^ a) := by
  intro h
  obtain ⟨F, hF, -⟩ := h.2 (by rintro ⟨a, ha⟩; exact absurd ha (by positivity))
  rw [centered_zero] at hF
  exact Set.notMem_empty F hF

/-- `signing_of_odd_prime_dvd` for every odd divisor other than `1`. -/
theorem signing_of_odd_divisor {p : ℕ} (hp : Odd p) (hp1 : p ≠ 1) (hpn : p ∣ n) :
    ∃ ε : Fin n → ℝ, IsSigning ε ∧ SignedSumZero n ε :=
  signing_of_odd_dvd hp hp1 hpn

/-- `least_lt_nu_of_two_pow` without `2 ≤ a`. -/
theorem least_lt_nu_all {a : ℕ} (hn : n = 2 ^ a) (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F ∈ centered n) :
    least F < nu n := lt_nu hn F hF

/-- `sup_lt_nu_of_two_pow` without `2 ≤ a`. -/
theorem sup_lt_nu_all {a : ℕ} (hn : n = 2 ^ a) : ∃ c < nu n, ∀ F ∈ centered n, least F ≤ c := sup_lt hn

end CenteredTwoRow.Hypotheses
