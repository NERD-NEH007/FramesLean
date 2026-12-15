module

public import SharpMoment39.NineEq
public import SharpMoment39.Gerzon

/-!
# Q2: for `n ≥ 10` columns, `J(Φ) = C(n,3) ∑ q_T² > 7/6`

In terms of the ordered sum `D₄ = 6 ∑ q_T²`, the claim is `D₄ > c_n = 42/(n(n-1)(n-2))`.
The deletion argument maps a bound `c` for `N` columns to `c (N-2)/(N+1)` for `N + 1`
columns, and `c_N (N-2)/(N+1) = c_{N+1}`; from `c_9 = 1/12` it gives `D₄ ≥ c_10 = 7/120`.

*Strict at `n = 10`.*  Equality would give `‖xᵢ‖² = 3/10` and make every whitened deletion
attain `1/72`, hence (Q1) a scaled SIC, whose columns have `‖·‖² = 1/3`.  Sherman–Morrison
then gives `|⟨xᵢ, xⱼ⟩|² = 7/300` for all `i ≠ j`: ten equiangular vectors in `ℂ³`, which do
not exist (`no_ten_equiangular`).

*`n > 10`.*  The strict form of the deletion step (`deletion_gt`) and induction.
-/

@[expose] public section

namespace SharpMoment39

open Matrix Finset ComplexConjugate SharpMoment38

lemma scaledSIC_nsq {Φ : Matrix (Fin 3) (Fin 9) ℂ} (h : IsScaledSIC Φ) (j : Fin 9) :
    nsq (cols Φ j) = 1 / 3 := by
  obtain ⟨v, hv, U, hU, hcol⟩ := h
  have hxc : cols Φ j = ((Real.sqrt 3 : ℂ)⁻¹) • (U *ᵥ v j) := hcol j
  rw [hxc, nsq_smul, nsq_unitary hU, sic_nsq hv, map_inv₀, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The case `n = 10`, strict. -/
theorem D4_ten_gt (Φ : Matrix (Fin 3) (Fin 10) ℂ) (hΦ : IsParseval Φ) :
    7 / 120 < D4 (cols Φ) := by
  have hx := (isParseval_cols_iff Φ).1 hΦ
  set x := cols Φ with hxdef
  by_contra hle
  push_neg at hle
  have heq := deletion_eq (N := 9) (by norm_num) (1 / 12) (by norm_num)
    (fun Φ hΦ => D4_nine Φ hΦ) hx (by norm_num; linarith)
  have hov : ∀ m i : Fin 10, i ≠ m → hh (x m) (x i) = 7 / 300 := by
    intro m i him
    obtain ⟨hwm, t, hT, hDt, hrel⟩ := heq m
    have hwi := (heq i).1
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq him
    set Φ' : Matrix (Fin 3) (Fin 9) ℂ :=
      Matrix.of fun r j => (rk1 t (x m) *ᵥ x (m.succAbove j)) r with hΦ'
    have hc' : cols Φ' = fun j => rk1 t (x m) *ᵥ x (m.succAbove j) := by
      funext j r; simp [cols, hΦ']
    have hP' : IsParseval Φ' := (isParseval_cols_iff _).2 (by rw [hc']; exact hT)
    have h72 : moment2 Φ' = 1 / 72 := by
      have := six_mul_moment2 Φ'
      rw [hc', hDt] at this
      linarith
    have hS := scaledSIC_of_moment Φ' hP' h72
    have hn := scaledSIC_nsq hS j
    rw [hc'] at hn
    simp only at hn
    rw [nsq_rk1, hwm, hwi] at hn
    rw [hwm] at hrel
    norm_num at hrel hn
    nlinarith [hh_nonneg (x m) (x (m.succAbove j))]
  exact no_ten_equiangular x (3 / 10) (7 / 300) (by norm_num) (by norm_num)
    (fun i => by rw [(heq i).1]; norm_num) (fun i j hij => hov i j (Ne.symm hij))

/-- The bound `c_n = 42/(n(n-1)(n-2))` for the ordered sum `D₄`. -/
noncomputable def cD (n : ℕ) : ℝ := 42 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))

lemma cD_succ {n : ℕ} (hn : 3 ≤ n) : cD n * ((n : ℝ) - 2) / ((n : ℝ) + 1) = cD (n + 1) := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have h3 : (n : ℝ) + 1 ≠ 0 := by linarith
  unfold cD
  push_cast
  have e1 : (n : ℝ) + 1 - 1 = n := by ring
  have e2 : (n : ℝ) + 1 - 2 = n - 1 := by ring
  rw [e1, e2]
  field_simp

lemma cD_nonneg {n : ℕ} (hn : 3 ≤ n) : 0 ≤ cD n := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold cD
  apply div_nonneg (by norm_num)
  apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

theorem D4_gt_cD : ∀ n : ℕ, 10 ≤ n → ∀ Φ : Matrix (Fin 3) (Fin n) ℂ, IsParseval Φ →
    cD n < D4 (cols Φ) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro Φ hΦ
    have := D4_ten_gt Φ hΦ
    unfold cD; norm_num; linarith
  | succ n hn ih =>
    intro Φ hΦ
    have h := deletion_gt (N := n) (by omega) (cD n) (cD_nonneg (by omega)) ih
      ((isParseval_cols_iff Φ).1 hΦ)
    rwa [cD_succ (by omega)] at h

lemma choose_three_mul_six (n : ℕ) (hn : 3 ≤ n) :
    (n.choose 3 : ℝ) * 6 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have h := Nat.descFactorial_eq_factorial_mul_choose (k + 3) 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at h
  have e : (k + 3 - 2) = k + 1 := by omega
  have e' : (k + 3 - 1) = k + 2 := by omega
  rw [e, e'] at h
  simp only [Nat.sub_zero] at h
  have h' : ((k + 1) * ((k + 2) * ((k + 3) * 1)) : ℝ) = 6 * ((k + 3).choose 3 : ℝ) := by
    exact_mod_cast (by rw [h] : (k + 1) * ((k + 2) * ((k + 3) * 1)) =
      6 * (k + 3).choose 3)
  push_cast
  linarith

theorem momentTenStrict : MomentTenStrict := by
  intro n hn Φ hΦ
  have hD := D4_gt_cD n hn Φ hΦ
  have h6 := six_mul_moment2 Φ
  have hc := choose_three_mul_six n (by omega)
  have hnr : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    apply mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  unfold cD at hD
  rw [div_lt_iff₀ hpos] at hD
  unfold Jnorm
  rw [← hc] at hD
  nlinarith

end SharpMoment39

