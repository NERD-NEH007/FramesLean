import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace DeficitIdentity

variable {T R : Type*} {J : R → Type*} [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)]

/-- The monomial `∏ S, x S ^ e S`. -/
def mono (e : T → ℕ) (x : T → ℝ) : ℝ := ∏ S, x S ^ e S

/-- The relations hold at `x`: `mono (ex ρ) x = ∑ j, mono (ey ρ j) x`. -/
def Rel (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (x : T → ℝ) : Prop :=
  ∀ ρ, mono (ex ρ) x = ∑ j, mono (ey ρ j) x

/-- The share `x S ^ 2 / ∑ U, x U ^ 2`. -/
noncomputable def share (x : T → ℝ) (S : T) : ℝ := x S ^ 2 / ∑ U, x U ^ 2

/-- `G_w(x) = ∑ S, w S log (share x S)`. -/
noncomputable def G (w x : T → ℝ) : ℝ := ∑ S, w S * Real.log (share x S)

/-- `eta S = log x S - log F S`. -/
noncomputable def eta (F x : T → ℝ) (S : T) : ℝ := Real.log (x S) - Real.log (F S)

/-- The split of relation `ρ` at `F`. -/
noncomputable def theta (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F : T → ℝ) (ρ : R) (j : J ρ) : ℝ :=
  mono (ey ρ j) F / mono (ex ρ) F

/-- The normal vector `a_ρ` of relation `ρ` at `F`. -/
noncomputable def avec (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F : T → ℝ) (ρ : R) (S : T) : ℝ :=
  (ex ρ S : ℝ) - ∑ j, theta ex ey F ρ j * (ey ρ j S : ℝ)

/-- The entropy term `K`. -/
noncomputable def K (F x : T → ℝ) : ℝ :=
  Real.log (∑ S, share F S * Real.exp (2 * eta F x S)) - 2 * ∑ S, share F S * eta F x S

/-- `tau ρ j = ∑ S, ey ρ j S * eta S`. -/
noncomputable def tau (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ) (ρ : R) (j : J ρ) : ℝ :=
  ∑ S, (ey ρ j S : ℝ) * eta F x S

/-- The relation term `B_ρ`. -/
noncomputable def B (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ) (ρ : R) : ℝ :=
  Real.log (∑ j, theta ex ey F ρ j * Real.exp (tau ey F x ρ j)) - ∑ j, theta ex ey F ρ j * tau ey F x ρ j

theorem relation_step (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrF : Rel ex ey F) (hrx : Rel ex ey x) (ρ : R) :
    ∑ S, avec ex ey F ρ S * eta F x S = B ex ey F x ρ := by sorry

theorem size_step (F x : T → ℝ) (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) :
    Real.log (∑ S, x S ^ 2) - Real.log (∑ S, F S ^ 2) = 2 * ∑ S, share F S * eta F x S + K F x := by sorry

/-- **The deficit identity.** `w` and `lam` are real, of any signs. -/
theorem deficit_identity (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrF : Rel ex ey F) (hrx : Rel ex ey x)
    (hw : ∑ S, w S = 1) (hbal : ∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) :
    G w F - G w x = K F x + ∑ ρ, lam ρ * B ex ey F x ρ := by sorry

theorem K_eq_kl (F x : T → ℝ) (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) :
    K F x = ∑ S, share F S * Real.log (share F S / share x S) := by sorry

theorem B_eq_kl (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrF : Rel ex ey F) (hrx : Rel ex ey x) (ρ : R) :
    B ex ey F x ρ = ∑ j, theta ex ey F ρ j * Real.log (theta ex ey F ρ j / theta ex ey x ρ j) := by sorry

theorem K_nonneg (F x : T → ℝ) (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) : 0 ≤ K F x := by sorry

theorem B_nonneg (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrF : Rel ex ey F) (ρ : R) : 0 ≤ B ex ey F x ρ := by sorry

/-- Nonnegative multipliers: `F` maximizes `G_w` over all positive `x` that satisfy the relations. -/
theorem G_le_of_lam_nonneg (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrF : Rel ex ey F) (hrx : Rel ex ey x)
    (hw : ∑ S, w S = 1) (hbal : ∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S)
    (hlam : ∀ ρ, 0 ≤ lam ρ) :
    G w x ≤ G w F := by sorry

/-- With a nonnegative weight on the least shares of `F`: some share of `x` is at most every share of `F`. -/
theorem least_share_le (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrF : Rel ex ey F) (hrx : Rel ex ey x)
    (hw : ∑ S, w S = 1) (hbal : ∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S)
    (hlam : ∀ ρ, 0 ≤ lam ρ) (hw0 : ∀ S, 0 ≤ w S)
    (htie : ∀ S, w S ≠ 0 → ∀ U, share F S ≤ share F U) :
    ∃ S, ∀ U, share x S ≤ share F U := by sorry

end DeficitIdentity
