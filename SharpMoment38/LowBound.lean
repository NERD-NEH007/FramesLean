module

public import SharpMoment38.LowAlg
public import SharpMoment38.Spectral

/-!
# Low-energy case, part 2: the final estimate

With `F = Fp(z, k, x, y, v)` (parameters taken from an actual frame tensor, so the barred
variables are complex conjugates), the identity `Y_ident` writes `Y = Tt F F F` as
`64/27 + (nonnegative) + Q + 2 tr R³ + 2 tr W³` with Hermitian `R`, `W` of Frobenius norm
`‖R‖² = ‖W‖² = S`.  The quadratic part satisfies `Q ≥ min(1, 2 - 3z) S`, the cubic parts are
bounded below by `-1.505 S^{3/2}`, and the energy bound `E ≤ 17/10` makes `S` small enough.
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset ComplexConjugate

/-! ### Real forms of the low-energy quantities -/

/-- `Qf` with `x·x̄ = |x|²`, for real `z`, `k`. -/
noncomputable def Qr (z k0 k1 : ℝ) (x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℂ) : ℝ :=
  2 * Complex.normSq x0 * (1 + 3 * z * k0 ^ 2) + 2 * Complex.normSq x1 * (1 + 3 * z * k1 ^ 2) +
    2 * Complex.normSq x2 * (1 + 3 * z * (-k0 - k1) ^ 2) +
  4 * Complex.normSq y0 * (2 - 3 * z + 6 * z * k0 ^ 2) +
    4 * Complex.normSq y1 * (2 - 3 * z + 6 * z * k1 ^ 2) +
    4 * Complex.normSq y2 * (2 - 3 * z + 6 * z * (-k0 - k1) ^ 2) +
  Complex.normSq v0 * (4 * (1 + k0 ^ 2) + 12 * k0 ^ 2 * (1 + 4 * z - 8 * k0 ^ 2 * z)) +
    Complex.normSq v1 * (4 * (1 + k1 ^ 2) + 12 * k1 ^ 2 * (1 + 4 * z - 8 * k1 ^ 2 * z)) +
    Complex.normSq v2 * (4 * (1 + (-k0 - k1) ^ 2) +
      12 * (-k0 - k1) ^ 2 * (1 + 4 * z - 8 * (-k0 - k1) ^ 2 * z))

/-- `ssq` with `x·x̄ = |x|²`. -/
noncomputable def Sr (k0 k1 : ℝ) (x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℂ) : ℝ :=
  2 * (Complex.normSq x0 + Complex.normSq x1 + Complex.normSq x2) +
  4 * (Complex.normSq y0 + Complex.normSq y1 + Complex.normSq y2) +
  4 * ((1 + k0 ^ 2) * Complex.normSq v0 + (1 + k1 ^ 2) * Complex.normSq v1 +
    (1 + (-k0 - k1) ^ 2) * Complex.normSq v2)

lemma Sr_nonneg (k0 k1 : ℝ) (x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℂ) :
    0 ≤ Sr k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 := by
  unfold Sr
  have := Complex.normSq_nonneg x0; have := Complex.normSq_nonneg x1
  have := Complex.normSq_nonneg x2; have := Complex.normSq_nonneg y0
  have := Complex.normSq_nonneg y1; have := Complex.normSq_nonneg y2
  have h0 := Complex.normSq_nonneg v0; have h1 := Complex.normSq_nonneg v1
  have h2 := Complex.normSq_nonneg v2
  have := mul_nonneg (by positivity : (0:ℝ) ≤ 1 + k0 ^ 2) h0
  have := mul_nonneg (by positivity : (0:ℝ) ≤ 1 + k1 ^ 2) h1
  have := mul_nonneg (by positivity : (0:ℝ) ≤ 1 + (-k0 - k1) ^ 2) h2
  linarith

lemma Qf_eq (z k0 k1 : ℝ) (x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℂ) :
    Qf z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2)
      v0 v1 v2 (conj v0) (conj v1) (conj v2) = (Qr z k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℂ) := by
  simp only [Qf, Qr]
  push_cast
  simp only [← Complex.mul_conj]
  ring

lemma ssq_eq (k0 k1 : ℝ) (x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℂ) :
    ssq k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2)
      v0 v1 v2 (conj v0) (conj v1) (conj v2) = (Sr k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℂ) := by
  simp only [ssq, Sr]
  push_cast
  simp only [← Complex.mul_conj]
  ring

lemma Rp_herm (k0 k1 s2 : ℝ) (x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℂ) :
    (Rp k0 k1 s2 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2)
      v0 v1 v2 (conj v0) (conj v1) (conj v2)).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rp, Matrix.conjTranspose_apply, Matrix.cons_val] <;> ring

lemma Wp_herm (k0 k1 s2 : ℝ) (x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℂ) :
    (Wp k0 k1 s2 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2)
      v0 v1 v2 (conj v0) (conj v1) (conj v2)).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Wp, Matrix.conjTranspose_apply, Matrix.cons_val] <;> ring

lemma tr3_eq_trace {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : tr3 M = (M ^ 3).trace := by
  rw [pow_three, ← Matrix.mul_assoc]
  simp only [tr3, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_comm

/-- Eigenvalue data of a traceless Hermitian matrix with known Frobenius norm. -/
lemma eig_data {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (hM : M.IsHermitian)
    (hd : ∀ i, M i i = 0) (S : ℝ) (hF : ∑ i, ∑ j, M i j * M j i = (S : ℂ)) :
    ∑ i, hM.eigenvalues i = 0 ∧ ∑ i, hM.eigenvalues i ^ 2 = S ∧
      tr3 M = ((∑ i, hM.eigenvalues i ^ 3 : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := herm_trace hM
    have h0 : M.trace = 0 := by simp [Matrix.trace, hd]
    rw [h0] at h
    have h1 : ((∑ i, hM.eigenvalues i : ℝ) : ℂ) = 0 := by
      push_cast; exact h.symm
    exact_mod_cast h1
  · have h := herm_frob hM
    have e : ∑ i, ∑ j, M i j * star (M i j) = ∑ i, ∑ j, M i j * M j i := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← Matrix.conjTranspose_apply, hM.eq]
    rw [e, hF] at h
    have h1 : ((∑ i, hM.eigenvalues i ^ 2 : ℝ) : ℂ) = S := by
      push_cast; exact h.symm
    exact_mod_cast h1
  · rw [tr3_eq_trace, herm_trace_pow hM 3]
    push_cast
    rfl

lemma Qr_ge (z k0 k1 m : ℝ) (x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℂ) (hz : 0 ≤ z) (hz1 : z ≤ 1 / 2)
    (hk0 : k0 ^ 2 ≤ 2 / 3) (hk1 : k1 ^ 2 ≤ 2 / 3) (hk2 : (-k0 - k1) ^ 2 ≤ 2 / 3)
    (hm1 : m ≤ 1) (hm2 : m ≤ 2 - 3 * z) :
    m * Sr k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 ≤ Qr z k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 := by
  have hv : ∀ k : ℝ, k ^ 2 ≤ 2 / 3 →
      0 ≤ 4 * (1 + k ^ 2) + 12 * k ^ 2 * (1 + 4 * z - 8 * k ^ 2 * z) - 4 * m * (1 + k ^ 2) := by
    intro k hk
    have h1 : 0 ≤ 1 + 4 * z - 8 * k ^ 2 * z := by
      nlinarith [mul_nonneg hz (by linarith : (0:ℝ) ≤ 2 / 3 - k ^ 2)]
    have h2 : 0 ≤ 12 * k ^ 2 * (1 + 4 * z - 8 * k ^ 2 * z) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 hm1) (by positivity : (0:ℝ) ≤ 1 + k ^ 2)]
  have hx : ∀ k : ℝ, 0 ≤ 2 * (1 + 3 * z * k ^ 2) - 2 * m := by
    intro k; nlinarith [mul_nonneg hz (sq_nonneg k)]
  have hy : ∀ k : ℝ, 0 ≤ 4 * (2 - 3 * z + 6 * z * k ^ 2) - 4 * m := by
    intro k; nlinarith [mul_nonneg hz (sq_nonneg k)]
  have e : Qr z k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 - m * Sr k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 =
      Complex.normSq x0 * (2 * (1 + 3 * z * k0 ^ 2) - 2 * m) +
      Complex.normSq x1 * (2 * (1 + 3 * z * k1 ^ 2) - 2 * m) +
      Complex.normSq x2 * (2 * (1 + 3 * z * (-k0 - k1) ^ 2) - 2 * m) +
      Complex.normSq y0 * (4 * (2 - 3 * z + 6 * z * k0 ^ 2) - 4 * m) +
      Complex.normSq y1 * (4 * (2 - 3 * z + 6 * z * k1 ^ 2) - 4 * m) +
      Complex.normSq y2 * (4 * (2 - 3 * z + 6 * z * (-k0 - k1) ^ 2) - 4 * m) +
      Complex.normSq v0 * (4 * (1 + k0 ^ 2) + 12 * k0 ^ 2 * (1 + 4 * z - 8 * k0 ^ 2 * z) -
        4 * m * (1 + k0 ^ 2)) +
      Complex.normSq v1 * (4 * (1 + k1 ^ 2) + 12 * k1 ^ 2 * (1 + 4 * z - 8 * k1 ^ 2 * z) -
        4 * m * (1 + k1 ^ 2)) +
      Complex.normSq v2 * (4 * (1 + (-k0 - k1) ^ 2) +
        12 * (-k0 - k1) ^ 2 * (1 + 4 * z - 8 * (-k0 - k1) ^ 2 * z) -
        4 * m * (1 + (-k0 - k1) ^ 2)) := by
    rw [Qr, Sr]; ring
  have := mul_nonneg (Complex.normSq_nonneg x0) (hx k0)
  have := mul_nonneg (Complex.normSq_nonneg x1) (hx k1)
  have := mul_nonneg (Complex.normSq_nonneg x2) (hx (-k0 - k1))
  have := mul_nonneg (Complex.normSq_nonneg y0) (hy k0)
  have := mul_nonneg (Complex.normSq_nonneg y1) (hy k1)
  have := mul_nonneg (Complex.normSq_nonneg y2) (hy (-k0 - k1))
  have := mul_nonneg (Complex.normSq_nonneg v0) (hv k0 hk0)
  have := mul_nonneg (Complex.normSq_nonneg v1) (hv k1 hk1)
  have := mul_nonneg (Complex.normSq_nonneg v2) (hv (-k0 - k1) hk2)
  linarith

set_option maxHeartbeats 1000000 in
lemma low_bound (z k0 k1 : ℝ) (x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℂ) (hz : 0 ≤ z)
    (hg : k0 ^ 2 + k1 ^ 2 + (k0 + k1) ^ 2 = 1)
    (hE : 43 / 27 + 3 / 2 * (z - 2 / 9) ^ 2 + Sr k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 ≤ 17 / 10) :
    64 / 27 ≤ (Tt (Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0)
        (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2))
      (Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0)
        (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2))
      (Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0)
        (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2))).re := by
  set s2 : ℝ := Real.sqrt 2 with hs2
  have hs : ((s2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, hs2, Real.sq_sqrt (by norm_num)]; norm_num
  have hgC : (k0 : ℂ) ^ 2 + (k1 : ℂ) ^ 2 + ((k0 : ℂ) + (k1 : ℂ)) ^ 2 = 1 := by
    exact_mod_cast hg
  set S := Sr k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 with hSdef
  have hS0 : 0 ≤ S := Sr_nonneg _ _ _ _ _ _ _ _ _ _ _
  have hR := Rp_herm k0 k1 s2 x0 x1 x2 y0 y1 y2 v0 v1 v2
  have hW := Wp_herm k0 k1 s2 x0 x1 x2 y0 y1 y2 v0 v1 v2
  obtain ⟨hR1, hR2, hR3⟩ := eig_data _ hR (fun i => by fin_cases i <;> simp [Rp]) S
    (by rw [Rp_frob (z : ℂ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgC hs, ssq_eq])
  obtain ⟨hW1, hW2, hW3⟩ := eig_data _ hW (fun i => by fin_cases i <;> simp [Wp]) S
    (by rw [Wp_frob (z : ℂ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgC hs, ssq_eq])
  set lR := hR.eigenvalues
  set lW := hW.eigenvalues
  have hY := Y_ident (z : ℂ) (k0 : ℂ) (k1 : ℂ) (s2 : ℂ) x0 x1 x2 (conj x0) (conj x1) (conj x2)
    y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) hgC hs
  rw [Qf_eq, hR3, hW3] at hY
  set Q := Qr z k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 with hQdef
  have hYr : (Tt (Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0)
        (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2))
      (Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0)
        (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2))
      (Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0)
        (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2))).re =
      64 / 27 + (9 * z - 2) ^ 2 / 54 + 66 * z ^ 3 * (k0 * k1 * (-k0 - k1)) ^ 2 + Q +
        2 * ∑ i, lR i ^ 3 + 2 * ∑ i, lW i ^ 3 := by
    rw [hY]
    have e : (64 / 27 + (9 * (z : ℂ) - 2) ^ 2 / 54 +
        66 * (z : ℂ) ^ 3 * ((k0 : ℂ) * k1 * (-k0 - k1)) ^ 2 + (Q : ℂ) +
        2 * ((∑ i, lR i ^ 3 : ℝ) : ℂ) + 2 * ((∑ i, lW i ^ 3 : ℝ) : ℂ)) =
        ((64 / 27 + (9 * z - 2) ^ 2 / 54 + 66 * z ^ 3 * (k0 * k1 * (-k0 - k1)) ^ 2 + Q +
        2 * ∑ i, lR i ^ 3 + 2 * ∑ i, lW i ^ 3 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.ofReal_re]
  rw [hYr]
  clear hYr hY
  -- cubic bounds
  set s := Real.sqrt S with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = S := Real.sq_sqrt hS0
  have c6 := cubic_scalar lR s (9129 / 10000) (-1826 / 10000) hs0 (by norm_num) (by norm_num)
    hR1 (by rw [hR2, hss]) (by simp; norm_num)
  have c7 := cubic_scalar lW s (9259 / 10000) (-1543 / 10000) hs0 (by norm_num) (by norm_num)
    hW1 (by rw [hW2, hss]) (by simp; norm_num)
  simp only [Fintype.card_fin] at c6 c7
  have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
  have hcub : -(301 / 100) * s ^ 3 ≤ 2 * ∑ i, lR i ^ 3 + 2 * ∑ i, lW i ^ 3 := by
    norm_num at c6 c7
    linarith
  -- bounds on `z` and `k`
  have hzq : (z - 2 / 9) ^ 2 ≤ 29 / 405 := by nlinarith
  have hz1 : z ≤ 1 / 2 := by nlinarith [sq_nonneg (z - 1 / 2)]
  have hk0 : k0 ^ 2 ≤ 2 / 3 := by nlinarith [sq_nonneg (2 * k1 + k0)]
  have hk1 : k1 ^ 2 ≤ 2 / 3 := by nlinarith [sq_nonneg (2 * k0 + k1)]
  have hk2 : (-k0 - k1) ^ 2 ≤ 2 / 3 := by nlinarith [sq_nonneg (k0 - k1)]
  have hQm : ∀ m : ℝ, m ≤ 1 → m ≤ 2 - 3 * z → m * S ≤ Q :=
    fun m hm1 hm2 => Qr_ge z k0 k1 m x0 x1 x2 y0 y1 y2 v0 v1 v2 hz hz1 hk0 hk1 hk2 hm1 hm2
  have hSb : S ≤ 29 / 270 - 3 / 2 * (z - 2 / 9) ^ 2 := by linarith
  have hextra : 0 ≤ (9 * z - 2) ^ 2 / 54 + 66 * z ^ 3 * (k0 * k1 * (-k0 - k1)) ^ 2 := by
    positivity
  -- choose `m`
  obtain ⟨m, hm1, hm2, hm0, hmS⟩ : ∃ m : ℝ, m ≤ 1 ∧ m ≤ 2 - 3 * z ∧ 0 ≤ m ∧
      (301 / 100) ^ 2 * S ≤ m ^ 2 := by
    by_cases hz3 : z ≤ 1 / 3
    · refine ⟨1, le_rfl, by linarith, by norm_num, ?_⟩
      nlinarith [sq_nonneg (z - 2 / 9)]
    · refine ⟨2 - 3 * z, by linarith, le_rfl, by linarith, ?_⟩
      nlinarith [sq_nonneg (z - 2 / 5)]
  have hms : 301 / 100 * s ≤ m := by
    by_contra h
    push Not at h
    have h1 : m ^ 2 < (301 / 100 * s) ^ 2 := by
      exact pow_lt_pow_left₀ h hm0 (by norm_num)
    have h2 : (301 / 100 * s) ^ 2 = (301 / 100) ^ 2 * S := by rw [mul_pow, hss]
    linarith
  have hQ := hQm m hm1 hm2
  rw [← hss] at hQ
  have h3 : 0 ≤ s ^ 2 * (m - 301 / 100 * s) := mul_nonneg (sq_nonneg s) (by linarith)
  have e3 : s ^ 2 * (m - 301 / 100 * s) = m * s ^ 2 - 301 / 100 * s ^ 3 := by ring
  linarith


set_option maxHeartbeats 1000000 in
lemma low_bound_eq (z k0 k1 : ℝ) (x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℂ) (hz : 0 ≤ z)
    (hg : k0 ^ 2 + k1 ^ 2 + (k0 + k1) ^ 2 = 1)
    (hE : 43 / 27 + 3 / 2 * (z - 2 / 9) ^ 2 + Sr k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 ≤ 17 / 10)
    (hY0 : (Tt (Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0)
          (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2))
        (Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0)
          (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2))
        (Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0)
          (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2))).re ≤ 64 / 27) :
    z = 2 / 9 ∧ k0 * k1 * (-k0 - k1) = 0 ∧ Sr k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 = 0 := by
  set s2 : ℝ := Real.sqrt 2 with hs2
  have hs : ((s2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, hs2, Real.sq_sqrt (by norm_num)]; norm_num
  have hgC : (k0 : ℂ) ^ 2 + (k1 : ℂ) ^ 2 + ((k0 : ℂ) + (k1 : ℂ)) ^ 2 = 1 := by
    exact_mod_cast hg
  set S := Sr k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 with hSdef
  have hS0 : 0 ≤ S := Sr_nonneg _ _ _ _ _ _ _ _ _ _ _
  have hR := Rp_herm k0 k1 s2 x0 x1 x2 y0 y1 y2 v0 v1 v2
  have hW := Wp_herm k0 k1 s2 x0 x1 x2 y0 y1 y2 v0 v1 v2
  obtain ⟨hR1, hR2, hR3⟩ := eig_data _ hR (fun i => by fin_cases i <;> simp [Rp]) S
    (by rw [Rp_frob (z : ℂ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgC hs, ssq_eq])
  obtain ⟨hW1, hW2, hW3⟩ := eig_data _ hW (fun i => by fin_cases i <;> simp [Wp]) S
    (by rw [Wp_frob (z : ℂ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgC hs, ssq_eq])
  set lR := hR.eigenvalues
  set lW := hW.eigenvalues
  have hY := Y_ident (z : ℂ) (k0 : ℂ) (k1 : ℂ) (s2 : ℂ) x0 x1 x2 (conj x0) (conj x1) (conj x2)
    y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) hgC hs
  rw [Qf_eq, hR3, hW3] at hY
  set Q := Qr z k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 with hQdef
  have hYr : (Tt (Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0)
        (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2))
      (Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0)
        (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2))
      (Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0)
        (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2))).re =
      64 / 27 + (9 * z - 2) ^ 2 / 54 + 66 * z ^ 3 * (k0 * k1 * (-k0 - k1)) ^ 2 + Q +
        2 * ∑ i, lR i ^ 3 + 2 * ∑ i, lW i ^ 3 := by
    rw [hY]
    have e : (64 / 27 + (9 * (z : ℂ) - 2) ^ 2 / 54 +
        66 * (z : ℂ) ^ 3 * ((k0 : ℂ) * k1 * (-k0 - k1)) ^ 2 + (Q : ℂ) +
        2 * ((∑ i, lR i ^ 3 : ℝ) : ℂ) + 2 * ((∑ i, lW i ^ 3 : ℝ) : ℂ)) =
        ((64 / 27 + (9 * z - 2) ^ 2 / 54 + 66 * z ^ 3 * (k0 * k1 * (-k0 - k1)) ^ 2 + Q +
        2 * ∑ i, lR i ^ 3 + 2 * ∑ i, lW i ^ 3 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.ofReal_re]
  rw [hYr] at hY0
  clear hYr hY
  -- cubic bounds
  set s := Real.sqrt S with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = S := Real.sq_sqrt hS0
  have c6 := cubic_scalar lR s (9129 / 10000) (-1826 / 10000) hs0 (by norm_num) (by norm_num)
    hR1 (by rw [hR2, hss]) (by simp; norm_num)
  have c7 := cubic_scalar lW s (9259 / 10000) (-1543 / 10000) hs0 (by norm_num) (by norm_num)
    hW1 (by rw [hW2, hss]) (by simp; norm_num)
  simp only [Fintype.card_fin] at c6 c7
  have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
  have hcub : -(301 / 100) * s ^ 3 ≤ 2 * ∑ i, lR i ^ 3 + 2 * ∑ i, lW i ^ 3 := by
    norm_num at c6 c7
    linarith
  -- bounds on `z` and `k`
  have hzq : (z - 2 / 9) ^ 2 ≤ 29 / 405 := by nlinarith
  have hz1 : z ≤ 1 / 2 := by nlinarith [sq_nonneg (z - 1 / 2)]
  have hk0 : k0 ^ 2 ≤ 2 / 3 := by nlinarith [sq_nonneg (2 * k1 + k0)]
  have hk1 : k1 ^ 2 ≤ 2 / 3 := by nlinarith [sq_nonneg (2 * k0 + k1)]
  have hk2 : (-k0 - k1) ^ 2 ≤ 2 / 3 := by nlinarith [sq_nonneg (k0 - k1)]
  have hQm : ∀ m : ℝ, m ≤ 1 → m ≤ 2 - 3 * z → m * S ≤ Q :=
    fun m hm1 hm2 => Qr_ge z k0 k1 m x0 x1 x2 y0 y1 y2 v0 v1 v2 hz hz1 hk0 hk1 hk2 hm1 hm2
  have hSb : S ≤ 29 / 270 - 3 / 2 * (z - 2 / 9) ^ 2 := by linarith
  have hextra : 0 ≤ (9 * z - 2) ^ 2 / 54 + 66 * z ^ 3 * (k0 * k1 * (-k0 - k1)) ^ 2 := by
    positivity
  -- choose `m`
  obtain ⟨m, hm1, hm2, hm0, hmS⟩ : ∃ m : ℝ, m ≤ 1 ∧ m ≤ 2 - 3 * z ∧ 0 ≤ m ∧
      (301 / 100) ^ 2 * S ≤ m ^ 2 := by
    by_cases hz3 : z ≤ 1 / 3
    · refine ⟨1, le_rfl, by linarith, by norm_num, ?_⟩
      nlinarith [sq_nonneg (z - 2 / 9)]
    · refine ⟨2 - 3 * z, by linarith, le_rfl, by linarith, ?_⟩
      nlinarith [sq_nonneg (z - 2 / 5)]
  have hms : 301 / 100 * s ≤ m := by
    by_contra h
    push Not at h
    have h1 : m ^ 2 < (301 / 100 * s) ^ 2 := by
      exact pow_lt_pow_left₀ h hm0 (by norm_num)
    have h2 : (301 / 100 * s) ^ 2 = (301 / 100) ^ 2 * S := by rw [mul_pow, hss]
    linarith
  have hQ := hQm m hm1 hm2
  rw [← hss] at hQ
  have h3 : 0 ≤ s ^ 2 * (m - 301 / 100 * s) := mul_nonneg (sq_nonneg s) (by linarith)
  have e3 : s ^ 2 * (m - 301 / 100 * s) = m * s ^ 2 - 301 / 100 * s ^ 3 := by ring
  have hex0 : (9 * z - 2) ^ 2 / 54 + 66 * z ^ 3 * (k0 * k1 * (-k0 - k1)) ^ 2 ≤ 0 := by
    linarith
  have hz29 : z = 2 / 9 := by
    have h66 : 0 ≤ 66 * z ^ 3 * (k0 * k1 * (-k0 - k1)) ^ 2 := by positivity
    have : (9 * z - 2) ^ 2 = 0 := by nlinarith [sq_nonneg (9 * z - 2)]
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  subst hz29
  have hk : k0 * k1 * (-k0 - k1) = 0 := by
    have : (k0 * k1 * (-k0 - k1)) ^ 2 = 0 := by nlinarith [sq_nonneg (k0 * k1 * (-k0 - k1))]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  refine ⟨rfl, hk, ?_⟩
  -- with `z = 2/9` take `m = 1`
  have hQ1 := hQm 1 le_rfl (by norm_num)
  rw [← hss] at hQ1
  have hS29 : S ≤ 29 / 270 := by nlinarith
  have hs1 : 301 / 100 * s < 1 := by
    have : (301 / 100 * s) ^ 2 < 1 := by rw [mul_pow, hss]; nlinarith
    nlinarith
  have h4 : s ^ 2 * (1 - 301 / 100 * s) ≤ 0 := by nlinarith
  have h5 : s ^ 2 = 0 := by
    have hpos : 0 < 1 - 301 / 100 * s := by linarith
    nlinarith [sq_nonneg s, mul_nonneg (sq_nonneg s) hpos.le]
  rw [← hss, h5]

end SharpMoment38
