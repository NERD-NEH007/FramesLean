import CenteredTwoRow.Proof

/-! The twelve theorems of `CenteredTwoRow.Statement`, restated word for word and proved. Each `example` at the end ties a
released theorem to its pinned version. -/
namespace CenteredTwoRow.Release
open Matrix Real

variable {n : ℕ}

/-- The upper bound: no real `2 × n` Parseval frame has least squared minor above `ν n`. -/
theorem least_le_nu (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F ∈ parseval ℝ 2 n) : least F ≤ nu n :=
  CenteredTwoRow.Pf.upper_bound F hF

/-- The equally spaced frame attains `ν n`. -/
theorem least_regFrame (hn : 3 ≤ n) : regFrame n ∈ parseval ℝ 2 n ∧ least (regFrame n) = nu n :=
  ⟨CenteredTwoRow.Pf.regFrame_parseval (by omega), CenteredTwoRow.Pf.regFrame_least (by omega)⟩

/-- The equality case: a real `2 × n` Parseval frame with least squared minor `ν n` is the equally spaced frame up to
an orthogonal `2 × 2` matrix on the left, a reordering of the columns and column signs. -/
theorem eq_regular_of_least_eq_nu (hn : 3 ≤ n) (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F ∈ parseval ℝ 2 n)
    (hL : least F = nu n) :
    ∃ (R : Matrix (Fin 2) (Fin 2) ℝ) (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℝ),
      R * Rᵀ = 1 ∧ IsSigning ε ∧ ∀ i k, F i k = ε k * (R * regFrame n) i (σ k) :=
  CenteredTwoRow.Pf.equality_case F hF hL

theorem signing_iff (hn : 3 ≤ n) :
    (∃ F ∈ centered n, least F = nu n) ↔ ∃ ε : Fin n → ℝ, IsSigning ε ∧ SignedSumZero n ε :=
  CenteredTwoRow.Pf.attained_iff_signing (by omega)

/-- An odd prime factor gives a signing with sum zero: with `n = p m`, give column `r + j m` the sign `(-1) ^ j`. -/
theorem signing_of_odd_prime_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) :
    ∃ ε : Fin n → ℝ, IsSigning ε ∧ SignedSumZero n ε :=
  CenteredTwoRow.Pf.signing_of_odd_dvd (hp.odd_of_ne_two hp2) hp.ne_one hpn

/-- For `n = 2 ^ a` no signing sums to zero. -/
theorem no_signing_of_two_pow {a : ℕ} (hn : n = 2 ^ a) (ε : Fin n → ℝ) (hε : IsSigning ε) :
    ¬ SignedSumZero n ε :=
  CenteredTwoRow.Pf.no_signing hn ε hε

/-- **The power-of-two law.** For `n ≥ 3` some centered real `2 × n` Parseval frame has least squared minor `ν n` if
and only if `n` is not a power of two. -/
theorem power_of_two_law (hn : 3 ≤ n) :
    (∃ F ∈ centered n, least F = nu n) ↔ ¬ ∃ a : ℕ, n = 2 ^ a :=
  CenteredTwoRow.Pf.law (by omega)

/-- For `n = 2 ^ a ≥ 4` every centered frame has least squared minor strictly below `ν n`. -/
theorem least_lt_nu_of_two_pow {a : ℕ} (ha : 2 ≤ a) (hn : n = 2 ^ a) (F : Matrix (Fin 2) (Fin n) ℝ)
    (hF : F ∈ centered n) : least F < nu n :=
  CenteredTwoRow.Pf.lt_nu hn F hF

/-- For `n ≥ 3` the maximum of the least squared minor over the centered frames is attained. -/
theorem exists_isMaxOn (hn : 3 ≤ n) : ∃ F ∈ centered n, IsMaxOn least (centered n) F :=
  CenteredTwoRow.Pf.max_attained hn

/-- For `n = 2 ^ a ≥ 4` the maximum over the centered frames is strictly below `ν n`. -/
theorem sup_lt_nu_of_two_pow {a : ℕ} (ha : 2 ≤ a) (hn : n = 2 ^ a) :
    ∃ c < nu n, ∀ F ∈ centered n, least F ≤ c :=
  CenteredTwoRow.Pf.sup_lt hn

theorem nu_six : nu 6 = 1 / 36 :=
  CenteredTwoRow.Pf.nu_six_value

/-- A centered `2 × 6` Parseval frame with least squared minor `1 / 36 = ν 6`, attained by exactly six column pairs. -/
theorem sixFrame_spec :
    sixFrame ∈ centered 6 ∧ least sixFrame = 1 / 36 ∧
      {c : Fin 2 ↪o Fin 6 | minor sixFrame c = least sixFrame}.ncard = 6 :=
  ⟨CenteredTwoRow.Pf.sixFrame_centered, CenteredTwoRow.Pf.sixFrame_least, CenteredTwoRow.Pf.sixFrame_ties⟩

example : type_of% @CenteredTwoRow.Release.least_le_nu = type_of% @CenteredTwoRow.least_le_nu := rfl
example : type_of% @CenteredTwoRow.Release.least_regFrame = type_of% @CenteredTwoRow.least_regFrame := rfl
example : type_of% @CenteredTwoRow.Release.eq_regular_of_least_eq_nu = type_of% @CenteredTwoRow.eq_regular_of_least_eq_nu := rfl
example : type_of% @CenteredTwoRow.Release.signing_iff = type_of% @CenteredTwoRow.signing_iff := rfl
example : type_of% @CenteredTwoRow.Release.signing_of_odd_prime_dvd = type_of% @CenteredTwoRow.signing_of_odd_prime_dvd := rfl
example : type_of% @CenteredTwoRow.Release.no_signing_of_two_pow = type_of% @CenteredTwoRow.no_signing_of_two_pow := rfl
example : type_of% @CenteredTwoRow.Release.power_of_two_law = type_of% @CenteredTwoRow.power_of_two_law := rfl
example : type_of% @CenteredTwoRow.Release.least_lt_nu_of_two_pow = type_of% @CenteredTwoRow.least_lt_nu_of_two_pow := rfl
example : type_of% @CenteredTwoRow.Release.exists_isMaxOn = type_of% @CenteredTwoRow.exists_isMaxOn := rfl
example : type_of% @CenteredTwoRow.Release.sup_lt_nu_of_two_pow = type_of% @CenteredTwoRow.sup_lt_nu_of_two_pow := rfl
example : type_of% @CenteredTwoRow.Release.nu_six = type_of% @CenteredTwoRow.nu_six := rfl
example : type_of% @CenteredTwoRow.Release.sixFrame_spec = type_of% @CenteredTwoRow.sixFrame_spec := rfl

end CenteredTwoRow.Release
