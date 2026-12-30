import DeficitIdentity.Proof

/-!
The nine theorems, restated word for word and proved. Each `example` ties a theorem to its pinned version. All nine are
stated over `Type*`, so the tie names the universe levels, the same on both sides.
-/

namespace DeficitIdentity.Release

variable {T R : Type*} {J : R → Type*} [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)]

theorem relation_step (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrF : Rel ex ey F) (hrx : Rel ex ey x) (ρ : R) :
    ∑ S, avec ex ey F ρ S * eta F x S = B ex ey F x ρ :=
  DeficitIdentity.Work.relation_step_pf ex ey F x hF hx hrF hrx ρ

theorem size_step (F x : T → ℝ) (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) :
    Real.log (∑ S, x S ^ 2) - Real.log (∑ S, F S ^ 2) = 2 * ∑ S, share F S * eta F x S + K F x :=
  DeficitIdentity.Work.size_step_pf F x hF hx

/-- **The deficit identity.** `w` and `lam` are real, of any signs. -/
theorem deficit_identity (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrF : Rel ex ey F) (hrx : Rel ex ey x)
    (hw : ∑ S, w S = 1) (hbal : ∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) :
    G w F - G w x = K F x + ∑ ρ, lam ρ * B ex ey F x ρ :=
  DeficitIdentity.Work.deficit_identity_pf ex ey F x w lam hF hx hrF hrx hw hbal

theorem K_eq_kl (F x : T → ℝ) (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) :
    K F x = ∑ S, share F S * Real.log (share F S / share x S) :=
  DeficitIdentity.Work.K_eq_kl_pf F x hF hx

theorem B_eq_kl (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrF : Rel ex ey F) (hrx : Rel ex ey x) (ρ : R) :
    B ex ey F x ρ = ∑ j, theta ex ey F ρ j * Real.log (theta ex ey F ρ j / theta ex ey x ρ j) :=
  DeficitIdentity.Work.B_eq_kl_pf ex ey F x hF hx hrF hrx ρ

theorem K_nonneg (F x : T → ℝ) (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) : 0 ≤ K F x :=
  DeficitIdentity.Work.K_nonneg_pf F x hF hx

theorem B_nonneg (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrF : Rel ex ey F) (ρ : R) : 0 ≤ B ex ey F x ρ :=
  DeficitIdentity.Work.B_nonneg_pf ex ey F x hF hx hrF ρ

/-- Nonnegative multipliers: `F` maximizes `G_w` over all positive `x` that satisfy the relations. -/
theorem G_le_of_lam_nonneg (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrF : Rel ex ey F) (hrx : Rel ex ey x)
    (hw : ∑ S, w S = 1) (hbal : ∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S)
    (hlam : ∀ ρ, 0 ≤ lam ρ) :
    G w x ≤ G w F :=
  DeficitIdentity.Work.G_le_of_lam_nonneg_pf ex ey F x w lam hF hx hrF hrx hw hbal hlam

/-- With a nonnegative weight on the least shares of `F`: some share of `x` is at most every share of `F`. -/
theorem least_share_le (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrF : Rel ex ey F) (hrx : Rel ex ey x)
    (hw : ∑ S, w S = 1) (hbal : ∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S)
    (hlam : ∀ ρ, 0 ≤ lam ρ) (hw0 : ∀ S, 0 ≤ w S)
    (htie : ∀ S, w S ≠ 0 → ∀ U, share F S ≤ share F U) :
    ∃ S, ∀ U, share x S ≤ share F U :=
  DeficitIdentity.Work.least_share_le_pf ex ey F x w lam hF hx hrF hrx hw hbal hlam hw0 htie

end DeficitIdentity.Release

universe u v w

example : type_of% @DeficitIdentity.Release.relation_step.{u, v, w} = type_of% @DeficitIdentity.relation_step.{u, v, w} := rfl
example : type_of% @DeficitIdentity.Release.size_step.{u} = type_of% @DeficitIdentity.size_step.{u} := rfl
example : type_of% @DeficitIdentity.Release.deficit_identity.{u, v, w} = type_of% @DeficitIdentity.deficit_identity.{u, v, w} := rfl
example : type_of% @DeficitIdentity.Release.K_eq_kl.{u} = type_of% @DeficitIdentity.K_eq_kl.{u} := rfl
example : type_of% @DeficitIdentity.Release.B_eq_kl.{u, v, w} = type_of% @DeficitIdentity.B_eq_kl.{u, v, w} := rfl
example : type_of% @DeficitIdentity.Release.K_nonneg.{u} = type_of% @DeficitIdentity.K_nonneg.{u} := rfl
example : type_of% @DeficitIdentity.Release.B_nonneg.{u, v, w} = type_of% @DeficitIdentity.B_nonneg.{u, v, w} := rfl
example : type_of% @DeficitIdentity.Release.G_le_of_lam_nonneg.{u, v, w} = type_of% @DeficitIdentity.G_le_of_lam_nonneg.{u, v, w} := rfl
example : type_of% @DeficitIdentity.Release.least_share_le.{u, v, w} = type_of% @DeficitIdentity.least_share_le.{u, v, w} := rfl
