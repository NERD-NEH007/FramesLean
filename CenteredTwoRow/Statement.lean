import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Filter.Extr

/-!
Centered real frames with two rows: the power-of-two law.

A real `2 × n` frame is *centered* when its columns sum to zero. The least squared `2 × 2` minor of a real `2 × n`
Parseval frame is at most `ν n = (4 / n²) sin² (π / n)` (`least_le_nu`), and equality holds exactly for the equally
spaced frame up to a rotation or reflection, a reordering of the columns and column signs
(`eq_regular_of_least_eq_nu`). A centered Parseval frame reaches `ν n` exactly when some signing of the equally spaced
columns sums to zero (`signing_iff`). Such a signing exists when an odd prime divides `n` and does not exist when `n`
is a power of two, because `X ^ n + 1` is irreducible over `ℚ` in that case. Hence, for `n ≥ 3`, the largest least
squared minor of a centered real `2 × n` Parseval frame equals `ν n` if and only if `n` is not a power of two
(`power_of_two_law`), and for `n = 2 ^ a` it is strictly smaller (`sup_lt_nu_of_two_pow`).

Conventions. Frames are real matrices with `2` rows and `n` columns. Parseval means `F * Fᴴ = 1` (for real matrices
`Fᴴ = Fᵀ`). Column sets are order embeddings `Fin 2 ↪o Fin n`. The definitions `minor`, `least` and `parseval`, the
`Fintype` instance, `nu` and `regFrame` are verbatim copies of those used for the balance law at real rank two. The
least squared minor of a Parseval frame is the least share `Δ_T² / Σ Δ²` of the frame; every real `2 × n` matrix of
rank two with columns summing to zero has the share of a centered Parseval frame (apply the inverse square root of
`F * Fᵀ` on the left), so nothing is lost by stating the results for Parseval frames.

What this file does NOT contain: the value of the maximum when `n` is a power of two (only that it is below `ν n`);
any statement about complex frames, about more than two rows, or about point sets; the reading of centered frames as
point configurations in a space of dimension `n - 3`; any tie count beyond the witness at `n = 6`.
-/
namespace CenteredTwoRow
open Matrix Real

/-! ### Verbatim copies of the balance-law definitions -/

variable {𝕂 : Type*} [RCLike 𝕂] {r n : ℕ}

noncomputable instance : Fintype (Fin r ↪o Fin n) := Fintype.ofFinite _

/-- Squared absolute minor on the columns `c`. -/
noncomputable def minor (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) : ℝ :=
  ‖(F.submatrix id c).det‖ ^ 2

/-- The least squared minor. -/
noncomputable def least (F : Matrix (Fin r) (Fin n) 𝕂) : ℝ := ⨅ c : Fin r ↪o Fin n, minor F c

/-- Parseval frames. -/
def parseval (𝕂 : Type*) [RCLike 𝕂] (r n : ℕ) : Set (Matrix (Fin r) (Fin n) 𝕂) := {F | F * Fᴴ = 1}

/-- `ν n = (4 / n²) sin² (π / n)`. -/
noncomputable def nu (n : ℕ) : ℝ := 4 / (n : ℝ) ^ 2 * sin (π / n) ^ 2

/-- The equally spaced frame: column `k` is `√(2/n) (cos (π k / n), sin (π k / n))`. -/
noncomputable def regFrame (n : ℕ) : Matrix (Fin 2) (Fin n) ℝ :=
  Matrix.of fun i k => √(2 / n) * ![cos (π * k / n), sin (π * k / n)] i

/-! ### Centered frames and signings -/

/-- Centered real `2 × n` Parseval frames: the columns sum to zero. -/
def centered (n : ℕ) : Set (Matrix (Fin 2) (Fin n) ℝ) :=
  {F | F ∈ parseval ℝ 2 n ∧ F *ᵥ (fun _ => (1 : ℝ)) = 0}

/-- A choice of sign for each column. -/
def IsSigning (ε : Fin n → ℝ) : Prop := ∀ k, ε k = 1 ∨ ε k = -1

/-- The signed sum `∑ ε k (cos (π k / n), sin (π k / n))` is zero; in complex form `∑ ε k z ^ k = 0`, `z = e^{iπ/n}`. -/
def SignedSumZero (n : ℕ) (ε : Fin n → ℝ) : Prop :=
  (∑ k : Fin n, ε k * cos (π * ((k : ℕ) : ℝ) / n)) = 0 ∧ (∑ k : Fin n, ε k * sin (π * ((k : ℕ) : ℝ) / n)) = 0

/-- The witness at `n = 6`: the equally spaced frame with column signs `+, +, -, -, +, +`. -/
noncomputable def sixFrame : Matrix (Fin 2) (Fin 6) ℝ :=
  !![√3 / 3, 1 / 2, -(√3 / 6), 0, -(√3 / 6), -(1 / 2);
     0, √3 / 6, -(1 / 2), -(√3 / 3), 1 / 2, √3 / 6]

/-! ### 1: the free problem at two rows -/

/-- The upper bound: no real `2 × n` Parseval frame has least squared minor above `ν n`. -/
theorem least_le_nu (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F ∈ parseval ℝ 2 n) : least F ≤ nu n := by sorry

/-- The equally spaced frame attains `ν n`. -/
theorem least_regFrame (hn : 3 ≤ n) : regFrame n ∈ parseval ℝ 2 n ∧ least (regFrame n) = nu n := by sorry

/-- The equality case: a real `2 × n` Parseval frame with least squared minor `ν n` is the equally spaced frame up to
an orthogonal `2 × 2` matrix on the left, a reordering of the columns and column signs. -/
theorem eq_regular_of_least_eq_nu (hn : 3 ≤ n) (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F ∈ parseval ℝ 2 n)
    (hL : least F = nu n) :
    ∃ (R : Matrix (Fin 2) (Fin 2) ℝ) (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℝ),
      R * Rᵀ = 1 ∧ IsSigning ε ∧ ∀ i k, F i k = ε k * (R * regFrame n) i (σ k) := by sorry

/-! ### 2: centered frames reach `ν n` exactly when a signing sums to zero -/

theorem signing_iff (hn : 3 ≤ n) :
    (∃ F ∈ centered n, least F = nu n) ↔ ∃ ε : Fin n → ℝ, IsSigning ε ∧ SignedSumZero n ε := by sorry

/-- An odd prime factor gives a signing with sum zero: with `n = p m`, give column `r + j m` the sign `(-1) ^ j`. -/
theorem signing_of_odd_prime_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) :
    ∃ ε : Fin n → ℝ, IsSigning ε ∧ SignedSumZero n ε := by sorry

/-- For `n = 2 ^ a` no signing sums to zero. -/
theorem no_signing_of_two_pow {a : ℕ} (hn : n = 2 ^ a) (ε : Fin n → ℝ) (hε : IsSigning ε) :
    ¬ SignedSumZero n ε := by sorry

/-! ### 3: the power-of-two law -/

/-- **The power-of-two law.** For `n ≥ 3` some centered real `2 × n` Parseval frame has least squared minor `ν n` if
and only if `n` is not a power of two. -/
theorem power_of_two_law (hn : 3 ≤ n) :
    (∃ F ∈ centered n, least F = nu n) ↔ ¬ ∃ a : ℕ, n = 2 ^ a := by sorry

/-- For `n = 2 ^ a ≥ 4` every centered frame has least squared minor strictly below `ν n`. -/
theorem least_lt_nu_of_two_pow {a : ℕ} (ha : 2 ≤ a) (hn : n = 2 ^ a) (F : Matrix (Fin 2) (Fin n) ℝ)
    (hF : F ∈ centered n) : least F < nu n := by sorry

/-- For `n ≥ 3` the maximum of the least squared minor over the centered frames is attained. -/
theorem exists_isMaxOn (hn : 3 ≤ n) : ∃ F ∈ centered n, IsMaxOn least (centered n) F := by sorry

/-- For `n = 2 ^ a ≥ 4` the maximum over the centered frames is strictly below `ν n`. -/
theorem sup_lt_nu_of_two_pow {a : ℕ} (ha : 2 ≤ a) (hn : n = 2 ^ a) :
    ∃ c < nu n, ∀ F ∈ centered n, least F ≤ c := by sorry

/-! ### 4: the witness at `n = 6` -/

theorem nu_six : nu 6 = 1 / 36 := by sorry

/-- A centered `2 × 6` Parseval frame with least squared minor `1 / 36 = ν 6`, attained by exactly six column pairs. -/
theorem sixFrame_spec :
    sixFrame ∈ centered 6 ∧ least sixFrame = 1 / 36 ∧
      {c : Fin 2 ↪o Fin 6 | minor sixFrame c = least sixFrame}.ncard = 6 := by sorry

end CenteredTwoRow
