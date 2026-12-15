module

public import SharpMoment38.LowEnergy
public import SharpMoment38.HighEnergy

/-!
# Equality in the low-energy case

If `E ≤ 17/10` and `Y ≤ 64/27`, then after a unitary change of basis the frame tensor is
exactly `F₀(2/9, k)` with `k₀ k₁ k₂ = 0` (no off-pattern part `R`).
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset ComplexConjugate

lemma Sr_eq_zero {k0 k1 : ℝ} {x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℂ}
    (h : Sr k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ v0 = 0 ∧ v1 = 0 ∧ v2 = 0 := by
  unfold Sr at h
  have a0 := Complex.normSq_nonneg x0; have a1 := Complex.normSq_nonneg x1
  have a2 := Complex.normSq_nonneg x2; have b0 := Complex.normSq_nonneg y0
  have b1 := Complex.normSq_nonneg y1; have b2 := Complex.normSq_nonneg y2
  have c0 := Complex.normSq_nonneg v0; have c1 := Complex.normSq_nonneg v1
  have c2 := Complex.normSq_nonneg v2
  have d0 := mul_nonneg (by positivity : (0:ℝ) ≤ 1 + k0 ^ 2) c0
  have d1 := mul_nonneg (by positivity : (0:ℝ) ≤ 1 + k1 ^ 2) c1
  have d2 := mul_nonneg (by positivity : (0:ℝ) ≤ 1 + (-k0 - k1) ^ 2) c2
  have hv : ∀ (k : ℝ) (v : ℂ), (1 + k ^ 2) * Complex.normSq v = 0 → v = 0 := by
    intro k v hk
    rcases mul_eq_zero.1 hk with h1 | h1
    · nlinarith [sq_nonneg k]
    · exact Complex.normSq_eq_zero.1 h1
  refine ⟨Complex.normSq_eq_zero.1 (by linarith), Complex.normSq_eq_zero.1 (by linarith),
    Complex.normSq_eq_zero.1 (by linarith), Complex.normSq_eq_zero.1 (by linarith),
    Complex.normSq_eq_zero.1 (by linarith), Complex.normSq_eq_zero.1 (by linarith),
    hv k0 v0 (by linarith), hv k1 v1 (by linarith), hv (-k0 - k1) v2 (by linarith)⟩

lemma Fp_zero (z k0 k1 : ℂ) :
    Fp z k0 k1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = F0t z k0 k1 := by
  funext a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [Fp, Rt]

variable {n : ℕ} {w : Fin n → ℝ} {u : Fin n → Fin 3 → ℂ}

/-- Equality in the low-energy case, diagonal auxiliary matrix. -/
theorem low_energy_diag_eq (hw : ∀ i, 0 ≤ w i) (hT : WTight w u) (hu : ∀ i, nsq (u i) = 1)
    (lam : Fin 3 → ℝ) (hlam : lam ≠ 0)
    (hnull : ∀ i, ∑ r, lam r * Complex.normSq (u i r) = 0)
    (hE : EE w u ≤ 17 / 10) (hY : Ycore w u ≤ 64 / 27) :
    ∃ k0 k1 : ℝ, k0 ^ 2 + k1 ^ 2 + (k0 + k1) ^ 2 = 1 ∧ k0 * k1 * (-k0 - k1) = 0 ∧
      Ften w u = F0t ((2 / 9 : ℝ) : ℂ) (k0 : ℂ) (k1 : ℂ) := by
  obtain ⟨z, k0, k1, x0, x1, x2, y0, y1, y2, v0, v1, v2, hz, hg, hF⟩ :=
    low_param hT hu lam hlam hnull
  have hz0 : 0 ≤ z := by
    rw [← hz]
    exact Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (hw i) (sq_nonneg _))
      (Finset.sum_nonneg fun b _ => sq_nonneg _)
  have hgC : (k0 : ℂ) ^ 2 + (k1 : ℂ) ^ 2 + ((k0 : ℂ) + (k1 : ℂ)) ^ 2 = 1 := by
    exact_mod_cast hg
  have hEq : EE w u = 43 / 27 + 3 / 2 * (z - 2 / 9) ^ 2 +
      Sr k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 := by
    have h := EE_eq_F (w := w) (u := u)
    rw [hF, E_ident (z : ℂ) (k0 : ℂ) (k1 : ℂ) 0 x0 x1 x2 (conj x0) (conj x1) (conj x2)
      y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) hgC,
      ssq_eq] at h
    have e : (43 / 27 + 3 / 2 * ((z : ℂ) - 2 / 9) ^ 2 +
        ((Sr k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℝ) : ℂ)) =
        ((43 / 27 + 3 / 2 * (z - 2 / 9) ^ 2 + Sr k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [e] at h
    exact_mod_cast h
  have hYT : (Tt (Ften w u) (Ften w u) (Ften w u)).re ≤ 64 / 27 := by
    rw [← Ycore_eq_Tt, Complex.ofReal_re]; exact hY
  rw [hF] at hYT
  obtain ⟨hz', hk, hS⟩ := low_bound_eq z k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 hz0 hg
    (by rw [← hEq]; exact hE) hYT
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Sr_eq_zero hS
  refine ⟨k0, k1, hg, hk, ?_⟩
  rw [hF, ← hz']
  simpa using Fp_zero (z : ℂ) (k0 : ℂ) (k1 : ℂ)

/-- Equality in the low-energy case. -/
theorem low_energy_eq {w : Fin 8 → ℝ} {u : Fin 8 → Fin 3 → ℂ} (hw : ∀ i, 0 ≤ w i)
    (hT : WTight w u) (hu : ∀ i, nsq (u i) = 1)
    (hE : EE w u ≤ 17 / 10) (hY : Ycore w u ≤ 64 / 27) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℂ, star M * M = 1 ∧ M * star M = 1 ∧
      ∃ k0 k1 : ℝ, k0 ^ 2 + k1 ^ 2 + (k0 + k1) ^ 2 = 1 ∧ k0 * k1 * (-k0 - k1) = 0 ∧
        Ften w (fun i => M *ᵥ u i) = F0t ((2 / 9 : ℝ) : ℂ) (k0 : ℂ) (k1 : ℂ) := by
  obtain ⟨t, ht, hnull⟩ := exists_null_herm u
  have hH := Hpar_isHermitian t
  set U : Matrix (Fin 3) (Fin 3) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) with hU
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  set M : Matrix (Fin 3) (Fin 3) ℂ := star U with hM
  have hM1 : star M * M = 1 := by rw [hM, star_star, hU2]
  have hM2 : M * star M = 1 := by rw [hM, star_star, hU1]
  set u' : Fin 8 → Fin 3 → ℂ := fun i => M *ᵥ u i with hu'
  have hT' : WTight w u' := WTight_mulVec M hM2 hT
  have hu'1 : ∀ i, nsq (u' i) = 1 := fun i => by rw [hu', nsq_mulVec M hM1, hu i]
  have hY' : Ycore w u' = Ycore w u := Ycore_mulVec M hM1
  have hEE : EE w u' = EE w u := EE_mulVec M hM1
  set lam := hH.eigenvalues with hlam
  have hdec := herm_decomp hH
  have hlam0 : lam ≠ 0 := by
    intro h0
    apply ht
    apply Hpar_eq_zero
    rw [hdec]
    have : diagonal (RCLike.ofReal ∘ hH.eigenvalues) = (0 : Matrix (Fin 3) (Fin 3) ℂ) := by
      rw [← hlam, h0]; ext i j; simp [diagonal]
    rw [this]; simp
  have hnull' : ∀ i, ∑ r, lam r * Complex.normSq (u' i r) = 0 := by
    intro i
    have h := hnull i
    rw [hdec] at h
    have e : star (u i) ⬝ᵥ ((U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U) *ᵥ u i) =
        ((∑ r, lam r * Complex.normSq (u' i r) : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hs : star (u i) ᵥ* U = star (u' i) := by
        rw [hu', hM, Matrix.star_mulVec, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_conjTranspose]
      rw [hs]
      simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply]
      push_cast
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Complex.mul_conj]
      simp only [Pi.star_apply, RCLike.star_def, hlam]
      have hur : (star U *ᵥ u i) r = u' i r := rfl
      rw [hur, mul_left_comm, mul_comm ((starRingEnd ℂ) (u' i r))]
      try rfl
    rw [e] at h
    exact_mod_cast h
  exact ⟨M, hM1, hM2, low_energy_diag_eq hw hT' hu'1 lam hlam0 hnull' (by rw [hEE]; exact hE)
    (by rw [hY']; exact hY)⟩

end SharpMoment38
