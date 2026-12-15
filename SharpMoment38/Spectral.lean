module

public import SharpMoment38.Imports

/-!
# Spectral utilities for Hermitian matrices

Traces of powers, Frobenius norms and operator bounds through the eigenvalues, and the
scalar cubic inequality `tr M³ ≥ -c ‖M‖³` for traceless Hermitian matrices.
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

lemma herm_decomp {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star (hA.eigenvectorUnitary : Matrix n n 𝕜) := by
  conv_lhs => rw [hA.spectral_theorem]
  rfl

lemma conj_diag_pow (U : Matrix n n 𝕜) (hU : star U * U = 1) (hU' : U * star U = 1)
    (d : n → 𝕜) (k : ℕ) :
    (U * diagonal d * star U) ^ k = U * diagonal (fun i => d i ^ k) * star U := by
  induction k with
  | zero => simp [hU']
  | succ k ih =>
    rw [pow_succ, ih]
    calc U * diagonal (fun i => d i ^ k) * star U * (U * diagonal d * star U)
        = U * (diagonal (fun i => d i ^ k) * (star U * U) * diagonal d) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i => d i ^ (k + 1)) * star U := by
          rw [hU, Matrix.mul_one, diagonal_mul_diagonal]
          congr 2; ext i; simp [pow_succ]

lemma herm_pow_decomp {A : Matrix n n 𝕜} (hA : A.IsHermitian) (k : ℕ) :
    A ^ k = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i => (hA.eigenvalues i : 𝕜) ^ k) *
        star (hA.eigenvectorUnitary : Matrix n n 𝕜) := by
  have hU : star (hA.eigenvectorUnitary : Matrix n n 𝕜) * hA.eigenvectorUnitary = 1 :=
    Unitary.coe_star_mul_self _
  have hU' : (hA.eigenvectorUnitary : Matrix n n 𝕜) * star (hA.eigenvectorUnitary : Matrix n n 𝕜)
      = 1 := Unitary.coe_mul_star_self _
  conv_lhs => rw [herm_decomp hA]
  rw [conj_diag_pow _ hU hU']
  rfl

lemma trace_conj_unitary (U X : Matrix n n 𝕜) (hU : star U * U = 1) :
    (U * X * star U).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma herm_trace_pow {A : Matrix n n 𝕜} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i, (hA.eigenvalues i : 𝕜) ^ k := by
  rw [herm_pow_decomp hA k, trace_conj_unitary _ _ (Unitary.coe_star_mul_self _)]
  simp [Matrix.trace_diagonal]

lemma herm_frob {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    ∑ i, ∑ j, A i j * star (A i j) = ∑ i, (hA.eigenvalues i : 𝕜) ^ 2 := by
  rw [← herm_trace_pow hA 2, pow_two]
  conv_rhs => rw [show A * A = A * Aᴴ by rw [hA.eq]]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma herm_trace {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.trace = ∑ i, (hA.eigenvalues i : 𝕜) := by
  have := herm_trace_pow hA 1
  simpa using this

lemma unitary_norm (U : Matrix n n 𝕜) (hU : star U * U = 1) (v : n → 𝕜) :
    star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [show Uᴴ * U = 1 from hU, Matrix.one_mulVec]

/-- Operator bound through the eigenvalues. -/
lemma herm_mulVec_norm_le {A : Matrix n n 𝕜} (hA : A.IsHermitian) {K : ℝ}
    (hK : ∀ i, hA.eigenvalues i ^ 2 ≤ K) (v : n → 𝕜) :
    RCLike.re (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)) ≤ K * RCLike.re (star v ⬝ᵥ v) := by
  set U : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜)
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : star (star U) * star U = 1 := by
    rw [star_star]; exact Unitary.coe_mul_star_self _
  set c := star U *ᵥ v with hc
  have hAv : A *ᵥ v = U *ᵥ (diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ c) := by
    conv_lhs => rw [herm_decomp hA]
    simp only [hc, Matrix.mulVec_mulVec, U, Matrix.mul_assoc]
  rw [hAv, unitary_norm U hU, ← unitary_norm (star U) hU2 v, ← hc]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, star_mul', Function.comp_apply,
    RCLike.star_def, RCLike.conj_ofReal, map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : RCLike.re ((RCLike.ofReal (hA.eigenvalues i) : 𝕜) * (starRingEnd 𝕜) (c i) *
      ((RCLike.ofReal (hA.eigenvalues i) : 𝕜) * c i)) =
      hA.eigenvalues i ^ 2 * RCLike.re ((starRingEnd 𝕜) (c i) * c i) := by
    rw [show (RCLike.ofReal (hA.eigenvalues i) : 𝕜) * (starRingEnd 𝕜) (c i) *
      ((RCLike.ofReal (hA.eigenvalues i) : 𝕜) * c i) =
      (RCLike.ofReal (hA.eigenvalues i ^ 2) : 𝕜) * ((starRingEnd 𝕜) (c i) * c i) by
        push_cast; ring]
    rw [RCLike.re_ofReal_mul]
  rw [h1]
  have h2 : 0 ≤ RCLike.re ((starRingEnd 𝕜) (c i) * c i) := by
    rw [mul_comm, RCLike.mul_conj]; norm_cast; positivity
  exact mul_le_mul_of_nonneg_right (hK i) h2

/-- Scalar inequality behind the cubic estimate: for real numbers `λ` with `∑ λ = 0`,
`∑ λ² = s²` and `n - 1 ≤ n a²`, we have `∑ λ³ ≥ -((a + 2b) + n a b²) s³` when
`a ≥ 0 ≥ b`. -/
lemma cubic_scalar {m : Type*} [Fintype m] (lam : m → ℝ) (s a b : ℝ) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hb : b ≤ 0)
    (hsum : ∑ i, lam i = 0) (hsq : ∑ i, lam i ^ 2 = s ^ 2)
    (hab : ((Fintype.card m : ℝ) - 1) ≤ (Fintype.card m : ℝ) * a ^ 2) :
    -((a + 2 * b) + (Fintype.card m : ℝ) * a * b ^ 2) * s ^ 3 ≤ ∑ i, lam i ^ 3 := by
  classical
  set N : ℝ := ((Fintype.card m : ℕ) : ℝ)
  -- each eigenvalue is at most `a s` in absolute value
  have hbnd : ∀ i, lam i ^ 2 ≤ a ^ 2 * s ^ 2 := by
    intro i
    have hrest : ∑ j ∈ Finset.univ.erase i, lam j = - lam i := by
      have := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i)
      linarith
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase i) (f := lam)
    rw [hrest, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hcs
    have hrest2 : ∑ j ∈ Finset.univ.erase i, lam j ^ 2 = s ^ 2 - lam i ^ 2 := by
      have := Finset.add_sum_erase Finset.univ (fun j => lam j ^ 2) (Finset.mem_univ i)
      linarith
    rw [hrest2] at hcs
    have hcard : 1 ≤ Fintype.card m := Fintype.card_pos_iff.2 ⟨i⟩
    have hcast : ((Fintype.card m - 1 : ℕ) : ℝ) = N - 1 := by
      rw [Nat.cast_sub hcard]; simp [N]
    rw [hcast] at hcs
    have hN : (1 : ℝ) ≤ N := by simp only [N]; exact_mod_cast hcard
    -- `(-λ)² ≤ (N - 1)(s² - λ²)`, so `N λ² ≤ (N - 1) s² ≤ N a² s²`
    have h1 : N * lam i ^ 2 ≤ (N - 1) * s ^ 2 := by nlinarith
    have h2 : (N - 1) * s ^ 2 ≤ N * a ^ 2 * s ^ 2 := by
      have := mul_le_mul_of_nonneg_right hab (sq_nonneg s)
      linarith
    have h3 : N * lam i ^ 2 ≤ N * (a ^ 2 * s ^ 2) := by linarith
    exact le_of_mul_le_mul_left h3 (by linarith)
  have hle : ∀ i, -lam i ≤ a * s := by
    intro i
    by_contra h
    push Not at h
    have h0 : 0 ≤ a * s := mul_nonneg ha hs
    nlinarith [hbnd i]
  have hterm : ∀ i, (-lam i) ^ 3 - (a + 2 * b) * s * (-lam i) ^ 2 +
      (2 * a * b + b ^ 2) * s ^ 2 * (-lam i) - a * b ^ 2 * s ^ 3 ≤ 0 := by
    intro i
    have e : (-lam i) ^ 3 - (a + 2 * b) * s * (-lam i) ^ 2 +
      (2 * a * b + b ^ 2) * s ^ 2 * (-lam i) - a * b ^ 2 * s ^ 3 =
        (-lam i - a * s) * (-lam i - b * s) ^ 2 := by ring
    rw [e]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hle i]) (sq_nonneg _)
  have hsum3 := Finset.sum_nonpos (s := Finset.univ) fun i _ => hterm i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum3
  have e1 : ∑ i, (-lam i) ^ 3 = -∑ i, lam i ^ 3 := by
    rw [← Finset.sum_neg_distrib]; congr 1; ext i; ring
  have e2 : ∑ i, (-lam i) ^ 2 = s ^ 2 := by rw [← hsq]; congr 1; ext i; ring
  have e3 : ∑ i, (-lam i) = 0 := by rw [Finset.sum_neg_distrib, hsum, neg_zero]
  rw [e1, e2, e3] at hsum3
  nlinarith [hsum3]

end SharpMoment38
