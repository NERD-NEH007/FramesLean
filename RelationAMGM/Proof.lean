import RelationAMGM.Statement

/-!
Proofs of the six pinned theorems, from the pinned definitions `mono`, `alpha` and `logC` only.

The one analytic input is `Real.log_le_sub_one_of_pos` (`log t ≤ t - 1`). It gives weighted AM-GM in logarithmic form
(`amgm_log`), used once for the size line and once for each relation. The lemmas ask for `0 ≤ theta` where the pinned
theorems ask for `0 < theta`.
-/
namespace RelationAMGM.Proof

variable {T R : Type*} {J : R → Type*} [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)]

/-- A sum of nonnegative weights equal to one has a positive weight. -/
theorem exists_pos_weight {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∃ i, 0 < w i := by
  by_contra h
  push Not at h
  have h0 : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hw i)
  rw [h0] at hw1
  exact zero_ne_one hw1

/-- Weighted AM-GM in logarithms: weights `w` of sum one, terms `t ≥ 0` that are positive where `w` is. -/
theorem amgm_log {ι : Type*} [Fintype ι] (w t : ι → ℝ) (B : ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (ht : ∀ i, 0 ≤ t i) (htw : ∀ i, 0 < w i → 0 < t i) (hB : ∑ i, t i ≤ B) :
    0 < B ∧ ∑ i, w i * Real.log (t i / w i) ≤ Real.log B := by
  obtain ⟨k, hk⟩ := exists_pos_weight w hw hw1
  have hB0 : 0 < B :=
    lt_of_lt_of_le (htw k hk) ((Finset.single_le_sum (fun i _ => ht i) (Finset.mem_univ k)).trans hB)
  refine ⟨hB0, ?_⟩
  have key : ∀ i, w i * Real.log (t i / w i) ≤ w i * Real.log B + (t i / B - w i) := by
    intro i
    rcases (hw i).eq_or_lt with h | h
    · rw [← h]
      simpa using div_nonneg (ht i) hB0.le
    · have hti := htw i h
      have h1 := Real.log_le_sub_one_of_pos (div_pos (div_pos hti h) hB0)
      rw [Real.log_div (div_pos hti h).ne' hB0.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h.le
      have h3 : w i * (t i / w i / B - 1) = t i / B - w i := by
        field_simp
      rw [h3, mul_sub] at h2
      linarith
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  have h4 : ∑ i, (w i * Real.log B + (t i / B - w i)) = Real.log B + ((∑ i, t i) / B - 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, hw1, one_mul]
  have h5 : (∑ i, t i) / B ≤ 1 := (div_le_one hB0).mpr hB
  rw [h4] at hs
  linarith

theorem mono_pos (e : T → ℕ) (x : T → ℝ) (hx : ∀ S, 0 < x S) : 0 < mono e x :=
  Finset.prod_pos fun S _ => pow_pos (hx S) _

theorem log_mono (e : T → ℕ) (x : T → ℝ) (hx : ∀ S, 0 < x S) :
    Real.log (mono e x) = ∑ S, (e S : ℝ) * Real.log (x S) := by
  unfold mono
  rw [Real.log_prod fun S _ => (pow_pos (hx S) _).ne']
  exact Finset.sum_congr rfl fun S _ => Real.log_pow _ _

/-- The size line, with the positivity of `H`. -/
theorem size_ineq (x c w : T → ℝ) (d : ℕ) (H : ℝ)
    (hx : ∀ S, 0 < x S) (hc : ∀ S, 0 ≤ c S) (hcw : ∀ S, 0 < w S → 0 < c S)
    (hw : ∀ S, 0 ≤ w S) (hw1 : ∑ S, w S = 1) (hH : ∑ S, c S * x S ^ d ≤ H) :
    0 < H ∧ ∑ S, w S * Real.log (c S / w S) + (d : ℝ) * ∑ S, w S * Real.log (x S) ≤ Real.log H := by
  obtain ⟨h0, h1⟩ := amgm_log w (fun S => c S * x S ^ d) H hw hw1
    (fun S => mul_nonneg (hc S) (pow_pos (hx S) d).le) (fun S h => mul_pos (hcw S h) (pow_pos (hx S) d)) hH
  refine ⟨h0, le_of_eq_of_le ?_ h1⟩
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rcases (hw S).eq_or_lt with h | h
  · rw [← h]
    simp
  · have h2 : c S * x S ^ d / w S = c S / w S * x S ^ d := by ring
    rw [h2, Real.log_mul (div_pos (hcw S h) h).ne' (pow_pos (hx S) d).ne', Real.log_pow]
    ring

/-- One relation; `0 ≤ theta` is enough. -/
theorem relation_ineq {J' : Type*} [Fintype J'] (x : T → ℝ) (ex : T → ℕ) (ey : J' → T → ℕ) (theta : J' → ℝ)
    (hx : ∀ S, 0 < x S) (htheta : ∀ j, 0 ≤ theta j) (htheta1 : ∑ j, theta j = 1)
    (hrel : ∑ j, mono (ey j) x ≤ mono ex x) :
    ∑ j, theta j * ((∑ S, (ey j S : ℝ) * Real.log (x S)) - Real.log (theta j))
      ≤ ∑ S, (ex S : ℝ) * Real.log (x S) := by
  have h1 := (amgm_log theta (fun j => mono (ey j) x) (mono ex x) htheta htheta1
    (fun j => (mono_pos _ _ hx).le) (fun j _ => mono_pos _ _ hx) hrel).2
  rw [log_mono ex x hx] at h1
  refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) h1
  rcases (htheta j).eq_or_lt with h | h
  · rw [← h]
    simp
  · rw [Real.log_div (mono_pos _ _ hx).ne' h.ne', log_mono _ _ hx]

/-- The exponents, regrouped by relation. -/
theorem sum_alpha_mul (d : ℕ) (w : T → ℝ) (lam : R → ℝ) (theta : (ρ : R) → J ρ → ℝ)
    (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ) (L : T → ℝ) :
    ∑ S, alpha d w lam theta ex ey S * L S = (d : ℝ) * ∑ S, w S * L S +
      ∑ ρ, lam ρ * ((∑ j, theta ρ j * ∑ S, (ey ρ j S : ℝ) * L S) - ∑ S, (ex ρ S : ℝ) * L S) := by
  have h1 : ∀ S, alpha d w lam theta ex ey S * L S = (d : ℝ) * (w S * L S) +
      ∑ ρ, lam ρ * ((∑ j, theta ρ j * ((ey ρ j S : ℝ) * L S)) - (ex ρ S : ℝ) * L S) := by
    intro S
    unfold alpha
    rw [add_mul, Finset.sum_mul, mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [mul_assoc, sub_mul, Finset.sum_mul]
    simp only [mul_assoc]
  simp only [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- The certified product in logarithms, with the positivity of `H`; `0 ≤ theta` is enough. -/
theorem log_ineq (x c w : T → ℝ) (d : ℕ) (H : ℝ) (lam : R → ℝ) (theta : (ρ : R) → J ρ → ℝ)
    (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ)
    (hx : ∀ S, 0 < x S) (hc : ∀ S, 0 ≤ c S) (hcw : ∀ S, 0 < w S → 0 < c S)
    (hw : ∀ S, 0 ≤ w S) (hw1 : ∑ S, w S = 1) (hH : ∑ S, c S * x S ^ d ≤ H)
    (hlam : ∀ ρ, 0 ≤ lam ρ) (htheta : ∀ ρ j, 0 ≤ theta ρ j) (htheta1 : ∀ ρ, ∑ j, theta ρ j = 1)
    (hrel : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x) :
    0 < H ∧ logC c w lam theta + ∑ S, alpha d w lam theta ex ey S * Real.log (x S) ≤ Real.log H := by
  obtain ⟨h0, h1⟩ := size_ineq x c w d H hx hc hcw hw hw1 hH
  refine ⟨h0, ?_⟩
  have h2 : ∑ ρ, lam ρ * ((∑ j, theta ρ j * ∑ S, (ey ρ j S : ℝ) * Real.log (x S)) -
      ∑ S, (ex ρ S : ℝ) * Real.log (x S)) ≤ ∑ ρ, lam ρ * ∑ j, theta ρ j * Real.log (theta ρ j) := by
    refine Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left ?_ (hlam ρ)
    have h3 := relation_ineq x (ex ρ) (ey ρ) (theta ρ) hx (htheta ρ) (htheta1 ρ) (hrel ρ)
    simp only [mul_sub, Finset.sum_sub_distrib] at h3
    linarith
  rw [sum_alpha_mul]
  unfold logC
  linarith

/-- From logarithms to `C * m ^ d ≤ H`. -/
theorem certified_ineq (x c w : T → ℝ) (d : ℕ) (H m : ℝ) (lam : R → ℝ) (theta : (ρ : R) → J ρ → ℝ)
    (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ)
    (hx : ∀ S, 0 < x S) (hc : ∀ S, 0 ≤ c S) (hcw : ∀ S, 0 < w S → 0 < c S)
    (hw : ∀ S, 0 ≤ w S) (hw1 : ∑ S, w S = 1) (hH : ∑ S, c S * x S ^ d ≤ H)
    (hlam : ∀ ρ, 0 ≤ lam ρ) (htheta : ∀ ρ j, 0 ≤ theta ρ j) (htheta1 : ∀ ρ, ∑ j, theta ρ j = 1)
    (hrel : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x)
    (halpha : ∀ S, 0 ≤ alpha d w lam theta ex ey S) (hsum : ∑ S, alpha d w lam theta ex ey S = d)
    (hm : 0 < m) (hmx : ∀ S, m ≤ x S) :
    Real.exp (logC c w lam theta) * m ^ d ≤ H := by
  obtain ⟨h0, h1⟩ := log_ineq x c w d H lam theta ex ey hx hc hcw hw hw1 hH hlam htheta htheta1 hrel
  have h2 : (d : ℝ) * Real.log m ≤ ∑ S, alpha d w lam theta ex ey S * Real.log (x S) := by
    rw [← hsum, Finset.sum_mul]
    exact Finset.sum_le_sum fun S _ =>
      mul_le_mul_of_nonneg_left (Real.log_le_log hm (hmx S)) (halpha S)
  calc Real.exp (logC c w lam theta) * m ^ d
      = Real.exp (logC c w lam theta + (d : ℝ) * Real.log m) := by
        rw [Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hm d)]
    _ ≤ Real.exp (Real.log H) := Real.exp_le_exp.mpr (by linarith)
    _ = H := Real.exp_log h0

/-- The frame form. -/
theorem share_ineq (x w : T → ℝ) (m : ℝ) (lam : R → ℝ) (theta : (ρ : R) → J ρ → ℝ)
    (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ)
    (hx : ∀ S, 0 < x S) (hw : ∀ S, 0 ≤ w S) (hw1 : ∑ S, w S = 1)
    (hlam : ∀ ρ, 0 ≤ lam ρ) (htheta : ∀ ρ j, 0 ≤ theta ρ j) (htheta1 : ∀ ρ, ∑ j, theta ρ j = 1)
    (hrel : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x)
    (halpha : ∀ S, 0 ≤ alpha 2 w lam theta ex ey S) (hsum : ∑ S, alpha 2 w lam theta ex ey S = 2)
    (hm : 0 < m) (hmx : ∀ S, m ≤ x S) :
    m ^ 2 / ∑ S, x S ^ 2 ≤ Real.exp (- logC (fun _ => 1) w lam theta) := by
  have hH : ∑ S, (fun _ : T => (1 : ℝ)) S * x S ^ 2 ≤ ∑ S, x S ^ 2 := by simp
  have h0 : 0 < ∑ S, x S ^ 2 :=
    (size_ineq x (fun _ => 1) w 2 _ hx (fun _ => zero_le_one) (fun _ _ => zero_lt_one) hw hw1 hH).1
  have h1 := certified_ineq x (fun _ => 1) w 2 (∑ S, x S ^ 2) m lam theta ex ey hx (fun _ => zero_le_one)
    (fun _ _ => zero_lt_one) hw hw1 hH hlam htheta htheta1 hrel halpha (by rw [hsum]; norm_num) hm hmx
  rw [div_le_iff₀ h0, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h1

theorem sharp_value :
    Real.exp (logC (T := Fin 3) (R := Fin 0) (J := fun _ => Fin 1)
      (fun _ => 1) (fun _ => 1 / 3) (fun _ => 0) (fun _ _ => 1)) = 3 := by
  have h : logC (T := Fin 3) (R := Fin 0) (J := fun _ => Fin 1)
      (fun _ => 1) (fun _ => 1 / 3) (fun _ => 0) (fun _ _ => 1) = Real.log 3 := by
    unfold logC
    simp
  rw [h, Real.exp_log (by norm_num)]

end RelationAMGM.Proof
