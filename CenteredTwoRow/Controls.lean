import CenteredTwoRow.Hypotheses

/-!
Changed statements that are false, and explicit members of the sets that the theorems speak about.
-/
namespace CenteredTwoRow.Controls
open Matrix Real CenteredTwoRow.Pf CenteredTwoRow.Hypotheses

/-! ### The upper bound -/

/-- `least_le_nu` with half the constant is false, at `regFrame 3`. -/
theorem half_nu_false : ¬ ∀ F ∈ parseval ℝ 2 3, least F ≤ nu 3 / 2 := by
  intro h
  have h1 := h _ (regFrame_parseval (by norm_num))
  rw [regFrame_least (by norm_num)] at h1
  linarith [nu_pos (n := 3) (by norm_num)]

/-- The least squared minor of `2 • regFrame 3` is `16 ν 3`. -/
theorem twice_regFrame_least : least ((2 : ℝ) • regFrame 3) = 16 * nu 3 := by
  have h : ∀ c, minor ((2 : ℝ) • regFrame 3) c = 16 * minor (regFrame 3) c := fun c => by
    rw [minor_two, minor_two]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [← regFrame_least (n := 3) (by norm_num), least, least, Real.mul_iInf_of_nonneg (by norm_num)]
  exact iInf_congr h

/-- `least_le_nu` without the Parseval condition is false. -/
theorem least_le_nu_needs_parseval : ¬ ∀ F : Matrix (Fin 2) (Fin 3) ℝ, least F ≤ nu 3 := by
  intro h
  have h1 := h ((2 : ℝ) • regFrame 3)
  rw [twice_regFrame_least] at h1
  linarith [nu_pos (n := 3) (by norm_num)]

/-! ### The power-of-two law -/

/-- The witness attains `ν 6`. -/
theorem six_attained : ∃ F ∈ centered 6, least F = nu 6 :=
  ⟨sixFrame, sixFrame_centered, by rw [sixFrame_least, nu_six_value]⟩

/-- The law with "`n` is odd" is false, at `n = 6`. -/
theorem odd_law_false : ¬ ∀ n : ℕ, 3 ≤ n → ((∃ F ∈ centered n, least F = nu n) ↔ Odd n) := by
  intro h
  exact absurd ((h 6 (by norm_num)).1 six_attained) (by decide)

/-! ### Centering matters -/

theorem regFrame_not_centered {n : ℕ} (hn : 2 ≤ n) : regFrame n ∉ centered n := by
  intro h
  have h1 := ((centered_iff _).1 h).2.2
  have h0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnn : ∀ k : Fin n, 0 ≤ regFrame n 1 k := fun k => by
    have hk : ((k : ℕ) : ℝ) ≤ n := by exact_mod_cast k.2.le
    rw [regFrame_one]
    refine mul_nonneg (Real.sqrt_nonneg _) (sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
    rw [div_le_iff₀ h0]
    exact mul_le_mul_of_nonneg_left hk pi_pos.le
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn k).1 h1 ⟨1, by omega⟩ (Finset.mem_univ _)
  rw [regFrame_one, Nat.cast_one, mul_one] at h2
  exact mul_ne_zero (sqrt_ne (by omega)) (sin_step_pos hn).ne' h2

theorem regFrame_four : regFrame 4 ∈ parseval ℝ 2 4 ∧ least (regFrame 4) = nu 4 ∧ regFrame 4 ∉ centered 4 :=
  ⟨regFrame_parseval (by norm_num), regFrame_least (by norm_num), regFrame_not_centered (by norm_num)⟩

/-! ### Signings -/

/-- `signing_of_odd_prime_dvd` without `p ≠ 2` is false, at `p = 2`, `n = 4`. -/
theorem signing_needs_ne_two :
    ¬ ∀ p n : ℕ, p.Prime → p ∣ n → ∃ ε : Fin n → ℝ, IsSigning ε ∧ SignedSumZero n ε := by
  intro h
  obtain ⟨ε, hε, h0⟩ := h 2 4 Nat.prime_two ⟨2, rfl⟩
  exact no_signing (a := 2) rfl ε hε h0

/-- An odd divisor `1` is not enough either. -/
theorem signing_needs_ne_one :
    ¬ ∀ p n : ℕ, Odd p → p ∣ n → ∃ ε : Fin n → ℝ, IsSigning ε ∧ SignedSumZero n ε := by
  intro h
  obtain ⟨ε, hε, h0⟩ := h 1 4 odd_one ⟨4, rfl⟩
  exact no_signing (a := 2) rfl ε hε h0

/-- The signs `+, +, -, -, +, +`. -/
def sixSigns : Fin 6 → ℝ := ![1, 1, -1, -1, 1, 1]

theorem sixSigns_isSigning : IsSigning sixSigns := by
  intro k; fin_cases k <;> simp [sixSigns]

/-- `sixFrame` is `regFrame 6` with these signs. -/
theorem sixFrame_eq : sixFrame = signed sixSigns (regFrame 6) := by
  have h3 : √(3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs : √(2 / ((6 : ℕ) : ℝ)) = √3 / 3 := by
    rw [show (2 / ((6 : ℕ) : ℝ)) = 3 / 3 ^ 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have a1 : π * ((1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = π / 6 := by push_cast; ring
  have a2 : π * ((2 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = π / 3 := by push_cast; ring
  have a3 : π * ((3 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = π / 2 := by push_cast; ring
  have a4 : π * ((4 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = π - π / 3 := by push_cast; ring
  have a5 : π * ((5 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = π - π / 6 := by push_cast; ring
  have a0 : π * ((0 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = 0 := by simp
  have r0 : ∀ k : Fin 6, signed sixSigns (regFrame 6) 0 k = sixSigns k * (√3 / 3 * cos (π * (k : ℕ) / (6 : ℕ))) :=
    fun k => by rw [signed_apply, regFrame_zero, hs]
  have r1 : ∀ k : Fin 6, signed sixSigns (regFrame 6) 1 k = sixSigns k * (√3 / 3 * sin (π * (k : ℕ) / (6 : ℕ))) :=
    fun k => by rw [signed_apply, regFrame_one, hs]
  ext i k
  fin_cases i
  · refine (?_ : sixFrame 0 k = _).trans (r0 k).symm
    fin_cases k
    · change √3 / 3 = 1 * (√3 / 3 * cos (π * ((0 : ℕ) : ℝ) / (6 : ℕ)))
      rw [a0, cos_zero]; ring
    · change 1 / 2 = 1 * (√3 / 3 * cos (π * ((1 : ℕ) : ℝ) / (6 : ℕ)))
      rw [a1, cos_pi_div_six]; linear_combination -(1 / 6) * h3
    · change -(√3 / 6) = -1 * (√3 / 3 * cos (π * ((2 : ℕ) : ℝ) / (6 : ℕ)))
      rw [a2, cos_pi_div_three]; ring
    · change 0 = -1 * (√3 / 3 * cos (π * ((3 : ℕ) : ℝ) / (6 : ℕ)))
      rw [a3, cos_pi_div_two]; ring
    · change -(√3 / 6) = 1 * (√3 / 3 * cos (π * ((4 : ℕ) : ℝ) / (6 : ℕ)))
      rw [a4, cos_pi_sub, cos_pi_div_three]; ring
    · change -(1 / 2) = 1 * (√3 / 3 * cos (π * ((5 : ℕ) : ℝ) / (6 : ℕ)))
      rw [a5, cos_pi_sub, cos_pi_div_six]; linear_combination (1 / 6) * h3
  · refine (?_ : sixFrame 1 k = _).trans (r1 k).symm
    fin_cases k
    · change 0 = 1 * (√3 / 3 * sin (π * ((0 : ℕ) : ℝ) / (6 : ℕ)))
      rw [a0, sin_zero]; ring
    · change √3 / 6 = 1 * (√3 / 3 * sin (π * ((1 : ℕ) : ℝ) / (6 : ℕ)))
      rw [a1, sin_pi_div_six]; ring
    · change -(1 / 2) = -1 * (√3 / 3 * sin (π * ((2 : ℕ) : ℝ) / (6 : ℕ)))
      rw [a2, sin_pi_div_three]; linear_combination (1 / 6) * h3
    · change -(√3 / 3) = -1 * (√3 / 3 * sin (π * ((3 : ℕ) : ℝ) / (6 : ℕ)))
      rw [a3, sin_pi_div_two]; ring
    · change 1 / 2 = 1 * (√3 / 3 * sin (π * ((4 : ℕ) : ℝ) / (6 : ℕ)))
      rw [a4, sin_pi_sub, sin_pi_div_three]; linear_combination -(1 / 6) * h3
    · change √3 / 6 = 1 * (√3 / 3 * sin (π * ((5 : ℕ) : ℝ) / (6 : ℕ)))
      rw [a5, sin_pi_sub, sin_pi_div_six]; ring

theorem sixSigns_sum : SignedSumZero 6 sixSigns := by
  have hs : √(2 / ((6 : ℕ) : ℝ)) ≠ 0 := sqrt_ne (by norm_num)
  obtain ⟨-, h0, h1⟩ := (centered_iff _).1 sixFrame_centered
  rw [sixFrame_eq] at h0 h1
  constructor
  · have : ∀ k : Fin 6, signed sixSigns (regFrame 6) 0 k =
        √(2 / ((6 : ℕ) : ℝ)) * (sixSigns k * cos (π * ((k : ℕ) : ℝ) / (6 : ℕ))) := fun k => by
      rw [signed_apply, regFrame_zero]; ring
    simp only [this, ← Finset.mul_sum] at h0
    exact (mul_eq_zero.1 h0).resolve_left hs
  · have : ∀ k : Fin 6, signed sixSigns (regFrame 6) 1 k =
        √(2 / ((6 : ℕ) : ℝ)) * (sixSigns k * sin (π * ((k : ℕ) : ℝ) / (6 : ℕ))) := fun k => by
      rw [signed_apply, regFrame_one]; ring
    simp only [this, ← Finset.mul_sum] at h1
    exact (mul_eq_zero.1 h1).resolve_left hs

/-- `no_signing_of_two_pow` without `n = 2 ^ a` is false, at `n = 6` with the signs `+, +, -, -, +, +`. -/
theorem no_signing_needs_two_pow : ¬ ∀ (n : ℕ) (ε : Fin n → ℝ), IsSigning ε → ¬ SignedSumZero n ε :=
  fun h => h 6 sixSigns sixSigns_isSigning sixSigns_sum

/-! ### The witness at `n = 6` -/

theorem sixFrame_least_ne : least sixFrame ≠ 1 / 12 := by rw [sixFrame_least]; norm_num

theorem sixFrame_ties_ne : {c : Fin 2 ↪o Fin 6 | minor sixFrame c = least sixFrame}.ncard ≠ 7 := by
  rw [sixFrame_ties]; norm_num

theorem regFrame_six_not_centered : regFrame 6 ∉ centered 6 := regFrame_not_centered (by norm_num)

/-- `eq_regular_of_least_eq_nu` with every sign `+1` is false, at `sixFrame`: the columns of `regFrame 6` do not sum to
zero, so neither do those of `R * regFrame 6` in any order. -/
theorem signs_needed : ¬ ∀ F ∈ parseval ℝ 2 6, least F = nu 6 →
    ∃ (R : Matrix (Fin 2) (Fin 2) ℝ) (σ : Equiv.Perm (Fin 6)), R * Rᵀ = 1 ∧ ∀ i k, F i k = (R * regFrame 6) i (σ k) := by
  intro h
  obtain ⟨hP, h0, h1⟩ := (centered_iff _).1 sixFrame_centered
  obtain ⟨R, σ, hR, hform⟩ := h sixFrame hP (by rw [sixFrame_least, nu_six_value])
  have key := sum_zero_of_form hR σ (fun _ => 1) (fun i k => by rw [one_mul]; exact hform i k)
    (Fin.forall_fin_two.2 ⟨h0, h1⟩)
  simp only [one_mul] at key
  exact regFrame_six_not_centered ((centered_iff _).2 ⟨regFrame_parseval (by norm_num), key 0, key 1⟩)

/-! ### The maximum at `n = 2`, and explicit centered frames -/

/-- `exists_isMaxOn` at `n = 2` is false: there is no centered frame. -/
theorem no_max_at_two : centered 2 = ∅ ∧ ¬ ∃ F ∈ centered 2, IsMaxOn least (centered 2) F :=
  ⟨centered_two, by rintro ⟨F, hF, -⟩; rw [centered_two] at hF; exact Set.notMem_empty F hF⟩

/-- A centered `2 × 3` frame. -/
noncomputable def threeFrame : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1 / √2, -(1 / √2), 0; 1 / √6, 1 / √6, -(2 / √6)]

theorem threeFrame_centered : threeFrame ∈ centered 3 := by
  have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h6 : √(6 : ℝ) * √6 = 6 := Real.mul_self_sqrt (by norm_num)
  have e2 : 1 / √(2 : ℝ) * (1 / √2) = 1 / 2 := by rw [div_mul_div_comm, h2, one_mul]
  have e6 : 1 / √(6 : ℝ) * (1 / √6) = 1 / 6 := by rw [div_mul_div_comm, h6, one_mul]
  have x0 : threeFrame 0 0 = 1 / √2 ∧ threeFrame 0 1 = -(1 / √2) ∧ threeFrame 0 2 = 0 := ⟨rfl, rfl, rfl⟩
  have x1 : threeFrame 1 0 = 1 / √6 ∧ threeFrame 1 1 = 1 / √6 ∧ threeFrame 1 2 = -(2 / √6) := ⟨rfl, rfl, rfl⟩
  rw [centered_iff, parseval_iff]
  simp only [Fin.sum_univ_three, x0.1, x0.2.1, x0.2.2, x1.1, x1.2.1, x1.2.2]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · linear_combination 2 * e2
  · ring
  · linear_combination 6 * e6
  · ring
  · ring

/-- A centered `2 × 4` frame. -/
noncomputable def fourFrame : Matrix (Fin 2) (Fin 4) ℝ :=
  !![1 / 2, -(1 / 2), 1 / 2, -(1 / 2); 1 / 2, 1 / 2, -(1 / 2), -(1 / 2)]

theorem fourFrame_centered : fourFrame ∈ centered 4 := by
  rw [centered_iff, parseval_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [fourFrame, Fin.sum_univ_four] <;> norm_num

theorem centered_nonempty : (centered 3).Nonempty ∧ (centered 4).Nonempty ∧ (centered 6).Nonempty :=
  ⟨⟨_, threeFrame_centered⟩, ⟨_, fourFrame_centered⟩, ⟨_, sixFrame_centered⟩⟩

end CenteredTwoRow.Controls
