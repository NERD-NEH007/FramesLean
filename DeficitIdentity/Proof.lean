import DeficitIdentity.Statement
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Proofs of the nine theorems. `Fintype R` is listed only where it is used or where the pinned theorem has it. Only the definitions of the pinned file are used, none of its theorems. The names end in
`_pf`; versions with fewer hypotheses, from which they follow, end in `_weak`.
-/

namespace DeficitIdentity.Work

variable {T R : Type*} {J : R → Type*} [Fintype T] [∀ ρ, Fintype (J ρ)]

/-! ### Positivity and logarithms -/

lemma log_one_div (a : ℝ) : Real.log (1 / a) = -Real.log a := by rw [one_div, Real.log_inv]

lemma sumsq_pos [Nonempty T] {x : T → ℝ} (hx : ∀ S, 0 < x S) : 0 < ∑ S, x S ^ 2 :=
  Finset.sum_pos (fun S _ => pow_pos (hx S) 2) Finset.univ_nonempty

lemma share_pos {x : T → ℝ} (hx : ∀ S, 0 < x S) (S : T) : 0 < share x S :=
  have : Nonempty T := ⟨S⟩
  div_pos (pow_pos (hx S) 2) (sumsq_pos hx)

lemma share_nonneg (x : T → ℝ) (S : T) : 0 ≤ share x S :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma sum_share {x : T → ℝ} (h : ∑ S, x S ^ 2 ≠ 0) : ∑ S, share x S = 1 := by
  unfold share
  rw [← Finset.sum_div, div_self h]

lemma mono_pos (e : T → ℕ) {x : T → ℝ} (hx : ∀ S, 0 < x S) : 0 < mono e x :=
  Finset.prod_pos fun S _ => pow_pos (hx S) _

lemma log_mono (e : T → ℕ) {x : T → ℝ} (hx : ∀ S, 0 < x S) :
    Real.log (mono e x) = ∑ S, (e S : ℝ) * Real.log (x S) := by
  unfold mono
  rw [Real.log_prod fun S _ => (pow_pos (hx S) _).ne']
  exact Finset.sum_congr rfl fun S _ => Real.log_pow _ _

lemma log_share {x : T → ℝ} (hx : ∀ S, 0 < x S) (S : T) :
    Real.log (share x S) = 2 * Real.log (x S) - Real.log (∑ U, x U ^ 2) := by
  have : Nonempty T := ⟨S⟩
  unfold share
  rw [Real.log_div (pow_pos (hx S) 2).ne' (sumsq_pos hx).ne', Real.log_pow]
  norm_num

omit [Fintype T] in
lemma exp_two_eta {F x : T → ℝ} (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (S : T) :
    Real.exp (2 * eta F x S) = (x S / F S) ^ 2 := by
  unfold eta
  rw [← Real.log_div (hx S).ne' (hF S).ne', two_mul, Real.exp_add, Real.exp_log (div_pos (hx S) (hF S)), sq]

omit [∀ ρ, Fintype (J ρ)] in
lemma tau_eq (ey : (ρ : R) → J ρ → T → ℕ) {F x : T → ℝ} (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S)
    (ρ : R) (j : J ρ) : tau ey F x ρ j = Real.log (mono (ey ρ j) x) - Real.log (mono (ey ρ j) F) := by
  rw [log_mono _ hx, log_mono _ hF, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun S _ => by unfold eta; ring

omit [∀ ρ, Fintype (J ρ)] in
lemma theta_pos (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) {F : T → ℝ} (hF : ∀ S, 0 < F S)
    (ρ : R) (j : J ρ) : 0 < theta ex ey F ρ j :=
  div_pos (mono_pos _ hF) (mono_pos _ hF)

lemma sum_theta (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) {F : T → ℝ} (hF : ∀ S, 0 < F S)
    (hrF : Rel ex ey F) (ρ : R) : ∑ j, theta ex ey F ρ j = 1 := by
  unfold theta
  rw [← Finset.sum_div, ← hrF ρ, div_self (mono_pos _ hF).ne']

lemma sum_theta_exp (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) {F x : T → ℝ} (hF : ∀ S, 0 < F S)
    (hx : ∀ S, 0 < x S) (hrx : Rel ex ey x) (ρ : R) :
    ∑ j, theta ex ey F ρ j * Real.exp (tau ey F x ρ j) = mono (ex ρ) x / mono (ex ρ) F := by
  rw [hrx ρ, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := mono_pos (ey ρ j) hF
  have h2 := mono_pos (ey ρ j) hx
  have h3 := mono_pos (ex ρ) hF
  rw [tau_eq ey hF hx, Real.exp_sub, Real.exp_log h1, Real.exp_log h2]
  unfold theta
  field_simp

lemma sum_share_exp {F x : T → ℝ} (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) :
    ∑ S, share F S * Real.exp (2 * eta F x S) = (∑ S, x S ^ 2) / ∑ S, F S ^ 2 := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  have : Nonempty T := ⟨S⟩
  have h1 := (sumsq_pos hF).ne'
  have h2 := (hF S).ne'
  rw [exp_two_eta hF hx]
  unfold share
  field_simp

/-! ### The two steps -/

/-- The relation step does not use the relation at `F`. -/
theorem relation_step_weak (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrx : Rel ex ey x) (ρ : R) :
    ∑ S, avec ex ey F ρ S * eta F x S = B ex ey F x ρ := by
  unfold B
  rw [sum_theta_exp ex ey hF hx hrx, Real.log_div (mono_pos _ hx).ne' (mono_pos _ hF).ne', log_mono _ hx,
    log_mono _ hF, ← Finset.sum_sub_distrib]
  have h : ∑ j, theta ex ey F ρ j * tau ey F x ρ j
      = ∑ S, (∑ j, theta ex ey F ρ j * (ey ρ j S : ℝ)) * eta F x S := by
    unfold tau
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun S _ => by unfold avec eta; ring

theorem relation_step_pf [Fintype R] (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (_ : Rel ex ey F) (hrx : Rel ex ey x) (ρ : R) :
    ∑ S, avec ex ey F ρ S * eta F x S = B ex ey F x ρ :=
  relation_step_weak ex ey F x hF hx hrx ρ

theorem size_step_pf (F x : T → ℝ) (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) :
    Real.log (∑ S, x S ^ 2) - Real.log (∑ S, F S ^ 2) = 2 * ∑ S, share F S * eta F x S + K F x := by
  unfold K
  rw [sum_share_exp hF hx]
  rcases isEmpty_or_nonempty T with h | h
  · simp
  · rw [Real.log_div (sumsq_pos hx).ne' (sumsq_pos hF).ne']
    ring

/-! ### The identity -/

lemma G_eq {w x : T → ℝ} (hx : ∀ S, 0 < x S) (hw : ∑ S, w S = 1) :
    G w x = 2 * ∑ S, w S * Real.log (x S) - Real.log (∑ S, x S ^ 2) := by
  have h : ∀ S, w S * Real.log (share x S)
      = 2 * (w S * Real.log (x S)) - w S * Real.log (∑ U, x U ^ 2) := fun S => by rw [log_share hx]; ring
  unfold G
  rw [Finset.sum_congr rfl fun S _ => h S, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul]

/-- The deficit identity does not use the relations at `F`. -/
theorem deficit_identity_weak [Fintype R] (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrx : Rel ex ey x)
    (hw : ∑ S, w S = 1) (hbal : ∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) :
    G w F - G w x = K F x + ∑ ρ, lam ρ * B ex ey F x ρ := by
  have hs := size_step_pf F x hF hx
  have hr : ∑ ρ, lam ρ * B ex ey F x ρ = ∑ S, (2 * share F S - 2 * w S) * eta F x S := by
    simp_rw [← relation_step_weak ex ey F x hF hx hrx, hbal, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun ρ _ => by ring
  have h1 : ∑ S, (2 * share F S - 2 * w S) * eta F x S
      = 2 * ∑ S, share F S * eta F x S - 2 * ∑ S, w S * eta F x S := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring
  have h2 : ∑ S, w S * eta F x S = ∑ S, w S * Real.log (x S) - ∑ S, w S * Real.log (F S) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ => by unfold eta; ring
  rw [G_eq hF hw, G_eq hx hw, hr, h1, h2]
  linarith

theorem deficit_identity_pf [Fintype R] (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (_ : Rel ex ey F) (hrx : Rel ex ey x)
    (hw : ∑ S, w S = 1) (hbal : ∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S) :
    G w F - G w x = K F x + ∑ ρ, lam ρ * B ex ey F x ρ :=
  deficit_identity_weak ex ey F x w lam hF hx hrx hw hbal

/-! ### The two KL forms -/

theorem K_eq_kl_pf (F x : T → ℝ) (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) :
    K F x = ∑ S, share F S * Real.log (share F S / share x S) := by
  rcases isEmpty_or_nonempty T with h | h
  · simp [K]
  have hs := size_step_pf F x hF hx
  have h1 : ∀ S, share F S * Real.log (share F S / share x S)
      = share F S * (Real.log (∑ S, x S ^ 2) - Real.log (∑ S, F S ^ 2)) - 2 * (share F S * eta F x S) := fun S => by
    rw [Real.log_div (share_pos hF S).ne' (share_pos hx S).ne', log_share hF, log_share hx]
    unfold eta
    ring
  rw [Finset.sum_congr rfl fun S _ => h1 S, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_share (sumsq_pos hF).ne', one_mul]
  linarith

theorem B_eq_kl_pf [Fintype R] (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrF : Rel ex ey F) (hrx : Rel ex ey x) (ρ : R) :
    B ex ey F x ρ = ∑ j, theta ex ey F ρ j * Real.log (theta ex ey F ρ j / theta ex ey x ρ j) := by
  have h1 : ∀ j, theta ex ey F ρ j * Real.log (theta ex ey F ρ j / theta ex ey x ρ j)
      = theta ex ey F ρ j * (Real.log (mono (ex ρ) x) - Real.log (mono (ex ρ) F))
        - theta ex ey F ρ j * tau ey F x ρ j := fun j => by
    rw [Real.log_div (theta_pos ex ey hF ρ j).ne' (theta_pos ex ey hx ρ j).ne', tau_eq ey hF hx]
    unfold theta
    rw [Real.log_div (mono_pos _ hF).ne' (mono_pos _ hF).ne', Real.log_div (mono_pos _ hx).ne' (mono_pos _ hx).ne']
    ring
  unfold B
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_theta ex ey hF hrF, one_mul,
    sum_theta_exp ex ey hF hx hrx, Real.log_div (mono_pos _ hx).ne' (mono_pos _ hF).ne']

/-! ### Signs -/

/-- Jensen for the exponential, in logarithmic form. -/
lemma jensen {ι : Type*} [Fintype ι] (q z : ι → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1) :
    ∑ i, q i * z i ≤ Real.log (∑ i, q i * Real.exp (z i)) := by
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := q) (p := z) (fun i _ => h0 i) h1
    (fun i _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h)).2 h

/-- `K` is nonnegative for all real `F` and `x`: no positivity is needed. -/
theorem K_nonneg_weak (F x : T → ℝ) : 0 ≤ K F x := by
  by_cases h : ∑ S, F S ^ 2 = 0
  · simp [K, share, h]
  · have := jensen (share F) (fun S => 2 * eta F x S) (share_nonneg F) (sum_share h)
    have h2 : ∑ S, share F S * (2 * eta F x S) = 2 * ∑ S, share F S * eta F x S := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring
    unfold K
    linarith

theorem K_nonneg_pf (F x : T → ℝ) (_ : ∀ S, 0 < F S) (_ : ∀ S, 0 < x S) : 0 ≤ K F x :=
  K_nonneg_weak F x

/-- `B` is nonnegative for every real `x`. -/
theorem B_nonneg_weak (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ)
    (hF : ∀ S, 0 < F S) (hrF : Rel ex ey F) (ρ : R) : 0 ≤ B ex ey F x ρ :=
  sub_nonneg.2 (jensen _ _ (fun j => (theta_pos ex ey hF ρ j).le) (sum_theta ex ey hF hrF ρ))

theorem B_nonneg_pf [Fintype R] (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x : T → ℝ)
    (hF : ∀ S, 0 < F S) (_ : ∀ S, 0 < x S) (hrF : Rel ex ey F) (ρ : R) : 0 ≤ B ex ey F x ρ :=
  B_nonneg_weak ex ey F x hF hrF ρ

/-! ### The corollaries -/

theorem G_le_of_lam_nonneg_pf [Fintype R] (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrF : Rel ex ey F) (hrx : Rel ex ey x)
    (hw : ∑ S, w S = 1) (hbal : ∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S)
    (hlam : ∀ ρ, 0 ≤ lam ρ) :
    G w x ≤ G w F := by
  have h := deficit_identity_weak ex ey F x w lam hF hx hrx hw hbal
  have h1 : 0 ≤ ∑ ρ, lam ρ * B ex ey F x ρ :=
    Finset.sum_nonneg fun ρ _ => mul_nonneg (hlam ρ) (B_nonneg_weak ex ey F x hF hrF ρ)
  have h2 := K_nonneg_weak F x
  linarith

theorem least_share_le_pf [Fintype R] (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (F x w : T → ℝ) (lam : R → ℝ)
    (hF : ∀ S, 0 < F S) (hx : ∀ S, 0 < x S) (hrF : Rel ex ey F) (hrx : Rel ex ey x)
    (hw : ∑ S, w S = 1) (hbal : ∀ S, 2 * share F S - 2 * w S = ∑ ρ, lam ρ * avec ex ey F ρ S)
    (hlam : ∀ ρ, 0 ≤ lam ρ) (hw0 : ∀ S, 0 ≤ w S)
    (htie : ∀ S, w S ≠ 0 → ∀ U, share F S ≤ share F U) :
    ∃ S, ∀ U, share x S ≤ share F U := by
  obtain ⟨S₀, -, hS₀⟩ : ∃ S ∈ Finset.univ, w S ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hw]; exact one_ne_zero)
  have : Nonempty T := ⟨S₀⟩
  obtain ⟨S, hS⟩ := Finite.exists_min (share x)
  have hG := G_le_of_lam_nonneg_pf ex ey F x w lam hF hx hrF hrx hw hbal hlam
  have h1 : Real.log (share x S) ≤ G w x := by
    calc Real.log (share x S) = ∑ U, w U * Real.log (share x S) := by rw [← Finset.sum_mul, hw, one_mul]
      _ ≤ G w x := Finset.sum_le_sum fun U _ =>
          mul_le_mul_of_nonneg_left (Real.log_le_log (share_pos hx S) (hS U)) (hw0 U)
  have h2 : G w F = Real.log (share F S₀) := by
    calc G w F = ∑ U, w U * Real.log (share F S₀) := Finset.sum_congr rfl fun U _ => by
          by_cases hU : w U = 0
          · rw [hU, zero_mul, zero_mul]
          · rw [le_antisymm (htie U hU S₀) (htie S₀ hS₀ U)]
      _ = Real.log (share F S₀) := by rw [← Finset.sum_mul, hw, one_mul]
  have h3 : share x S ≤ share F S₀ :=
    (Real.log_le_log_iff (share_pos hx S) (share_pos hF S₀)).1 (h1.trans (hG.trans h2.le))
  exact ⟨S, fun U => h3.trans (htie S₀ hS₀ U)⟩

end DeficitIdentity.Work
