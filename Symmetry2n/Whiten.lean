/-
Whitening (paper, §2): from raw columns `g_i` with `H = Σ g_i g_i^*`, `det H > 0`, an explicit
lower-triangular `T` with `T H T^* = I` gives a Parseval frame `T g` whose squared minors are
the raw ones divided by `det H`.
-/
module

public import Symmetry2n.Column

@[expose] public section

namespace Symmetry2n

open Matrix Finset Complex

/-- Sesquilinear expansion of a row Gram entry. -/
lemma sum_lin_mul_conj {n : ℕ} (g0 g1 : Fin n → ℂ) (α β γ δ : ℂ) :
    ∑ i, (α * g0 i + β * g1 i) * starRingEnd ℂ (γ * g0 i + δ * g1 i) =
      α * starRingEnd ℂ γ * ∑ i, g0 i * starRingEnd ℂ (g0 i) +
      α * starRingEnd ℂ δ * ∑ i, g0 i * starRingEnd ℂ (g1 i) +
      β * starRingEnd ℂ γ * ∑ i, g1 i * starRingEnd ℂ (g0 i) +
      β * starRingEnd ℂ δ * ∑ i, g1 i * starRingEnd ℂ (g1 i) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_add, map_mul]; ring

/-- Raw whitening. -/
theorem whiten_raw {n : ℕ} (g0 g1 : Fin n → ℂ)
    (hD : 0 < (∑ i, normSq (g0 i)) * (∑ i, normSq (g1 i)) -
      normSq (∑ i, g0 i * starRingEnd ℂ (g1 i))) :
    ∃ F : Matrix (Fin 2) (Fin n) ℂ, IsParseval F ∧ ∀ i j,
      normSq (minor2 F i j) = normSq (g0 i * g1 j - g0 j * g1 i) /
        ((∑ i, normSq (g0 i)) * (∑ i, normSq (g1 i)) -
          normSq (∑ i, g0 i * starRingEnd ℂ (g1 i))) := by
  set S0 := ∑ i, normSq (g0 i) with hS0
  set S1 := ∑ i, normSq (g1 i) with hS1
  set q := ∑ i, g0 i * starRingEnd ℂ (g1 i) with hq
  set D := S0 * S1 - normSq q with hDdef
  have hS0nn : 0 ≤ S0 := Finset.sum_nonneg fun i _ => normSq_nonneg _
  have hS1nn : 0 ≤ S1 := Finset.sum_nonneg fun i _ => normSq_nonneg _
  have hS0pos : 0 < S0 := by
    rcases hS0nn.lt_or_eq with h | h
    · exact h
    · exfalso; rw [hDdef, ← h, zero_mul] at hD; linarith [normSq_nonneg q]
  -- complex Gram entries
  have P00 : ∑ i, g0 i * starRingEnd ℂ (g0 i) = (S0 : ℂ) := by
    simp only [Complex.mul_conj, hS0, Complex.ofReal_sum]
  have P11 : ∑ i, g1 i * starRingEnd ℂ (g1 i) = (S1 : ℂ) := by
    simp only [Complex.mul_conj, hS1, Complex.ofReal_sum]
  have P10 : ∑ i, g1 i * starRingEnd ℂ (g0 i) = starRingEnd ℂ q := by
    rw [hq, map_sum]; refine Finset.sum_congr rfl fun i _ => ?_; simp [mul_comm]
  set t00 : ℝ := 1 / √S0 with ht00
  set t11 : ℝ := √(S0 / D) with ht11
  have hsq0 : √S0 ^ 2 = S0 := Real.sq_sqrt hS0nn
  have hs0pos : 0 < √S0 := Real.sqrt_pos.2 hS0pos
  have ht00sq : t00 ^ 2 * S0 = 1 := by rw [ht00, div_pow, hsq0]; field_simp
  have ht11sq : t11 ^ 2 = S0 / D := Real.sq_sqrt (div_nonneg hS0nn hD.le)
  set t10 : ℂ := -((t11 : ℂ) * starRingEnd ℂ q / (S0 : ℂ)) with ht10
  let F : Matrix (Fin 2) (Fin n) ℂ :=
    Matrix.of fun r i => if r = 0 then (t00 : ℂ) * g0 i + 0 * g1 i
      else t10 * g0 i + (t11 : ℂ) * g1 i
  have hF0 : ∀ i, F 0 i = (t00 : ℂ) * g0 i + 0 * g1 i := fun i => by simp [F]
  have hF1 : ∀ i, F 1 i = t10 * g0 i + (t11 : ℂ) * g1 i := fun i => by simp [F]
  have hS0c : (S0 : ℂ) ≠ 0 := by exact_mod_cast hS0pos.ne'
  have hDpos := hD
  refine ⟨F, ?_, ?_⟩
  · -- Parseval
    have e00 : (F * Fᴴ) 0 0 = 1 := by
      rw [mul_conjTranspose_apply]
      simp_rw [hF0]
      rw [sum_lin_mul_conj, P00, P11, P10]
      simp only [map_zero, mul_zero, zero_mul, add_zero, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, show t00 * t00 * S0 = t00 ^ 2 * S0 by ring,
        ht00sq, Complex.ofReal_one]
    have e01 : (F * Fᴴ) 0 1 = 0 := by
      rw [mul_conjTranspose_apply]
      simp_rw [hF0, hF1]
      rw [sum_lin_mul_conj, P00, P11, P10, ← hq]
      simp only [map_zero, zero_mul, add_zero, Complex.conj_ofReal, ht10, map_neg, map_div₀,
        map_mul, Complex.conj_conj]
      field_simp
      ring
    have e10 : (F * Fᴴ) 1 0 = 0 := by
      rw [mul_conjTranspose_apply]
      simp_rw [hF0, hF1]
      rw [sum_lin_mul_conj, P00, P11, P10, ← hq]
      simp only [map_zero, mul_zero, add_zero, Complex.conj_ofReal, ht10]
      field_simp
      ring
    have e11 : (F * Fᴴ) 1 1 = 1 := by
      rw [mul_conjTranspose_apply]
      simp_rw [hF1]
      rw [sum_lin_mul_conj, P00, P11, P10, ← hq]
      simp only [Complex.conj_ofReal, ht10, map_neg, map_div₀, map_mul, Complex.conj_conj]
      have hqq : q * starRingEnd ℂ q = (normSq q : ℂ) := Complex.mul_conj q
      have kr : t11 ^ 2 * (S0 * S1 - normSq q) = S0 := by
        rw [ht11sq, ← hDdef, div_mul_cancel₀ _ hD.ne']
      have key : (t11 : ℂ) ^ 2 * ((S0 : ℂ) * S1 - q * starRingEnd ℂ q) = S0 := by
        rw [hqq]; exact_mod_cast kr
      have hsu : (S0 : ℂ) * (S0 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hS0c
      linear_combination (S0 : ℂ)⁻¹ * key + ((t11 : ℂ) ^ 2 * (q * starRingEnd ℂ q) * (S0 : ℂ)⁻¹
        - (t11 : ℂ) ^ 2 * S1 + 1) * hsu
    ext r s
    fin_cases r <;> fin_cases s
    · simpa using e00
    · simpa using e01
    · simpa using e10
    · simpa using e11
  · intro i j
    have hm : minor2 F i j = ((t00 : ℂ) * t11) * (g0 i * g1 j - g0 j * g1 i) := by
      unfold minor2; rw [hF0, hF0, hF1, hF1]; ring
    rw [hm, Complex.normSq_mul, ← Complex.ofReal_mul, Complex.normSq_ofReal]
    have : t00 * t11 * (t00 * t11) = 1 / D := by
      have : t00 * t11 * (t00 * t11) = t00 ^ 2 * t11 ^ 2 := by ring
      rw [this, ht11sq]
      have h0 : t00 ^ 2 = 1 / S0 := by field_simp; linarith [ht00sq]
      rw [h0]; field_simp
    rw [this]; ring

/-- Whitening at the Bloch level: any configuration with `Dval > 0` gives a Parseval frame
whose squared minors are `rd / Dval`. -/
theorem exists_parseval_of_config {n : ℕ} (c : Fin n → ℝ) (w : Fin n → V3)
    (hc : ∀ i, 0 ≤ c i) (hw : ∀ i, UnitV (w i)) (hD : 0 < Dval c w) :
    ∃ F : Matrix (Fin 2) (Fin n) ℂ, IsParseval F ∧
      ∀ i j, normSq (minor2 F i j) = rd c w i j / Dval c w := by
  let g0 : Fin n → ℂ := fun i => (√(c i) : ℂ) * liftV (w i) 0
  let g1 : Fin n → ℂ := fun i => (√(c i) : ℂ) * liftV (w i) 1
  let g : Fin n → Fin 2 → ℂ := fun i => ![g0 i, g1 i]
  have hsc : ∀ i, √(c i) ^ 2 = c i := fun i => Real.sq_sqrt (hc i)
  -- weights and Bloch vectors of the raw columns
  have hwt : ∀ i, wt (g i) = c i := by
    intro i
    have := (liftV_spec (hw i)).1
    simp only [wt, g, g0, g1, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_mul,
      Complex.normSq_ofReal] at this ⊢
    rw [← mul_add, this, mul_one, ← sq, hsc]
  have hbv : ∀ i, bvec (g i) = c i • w i := by
    intro i
    have hl := (liftV_spec (hw i)).2
    rw [← hl]
    funext k
    fin_cases k
    · simp only [Fin.zero_eta, bvec_apply0, Pi.smul_apply, smul_eq_mul, g, g0, g1,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      have h := hsc i
      set s := √(c i)
      rw [← h]; ring
    · simp only [Fin.mk_one, bvec_apply1, Pi.smul_apply, smul_eq_mul, g, g0, g1,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      have h := hsc i
      set s := √(c i)
      rw [← h]; ring
    · simp only [Fin.reduceFinMk, bvec_apply2, Pi.smul_apply, smul_eq_mul, g, g0, g1,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      have h := hsc i
      set s := √(c i)
      rw [← h]; ring
  -- the raw readings are `rd`
  have hrd : ∀ i j, normSq (g0 i * g1 j - g0 j * g1 i) = rd c w i j := by
    intro i j
    have := normSq_det_eq (g i) (g j)
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [this, hwt, hwt, hbv, hbv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    unfold rd; ring
  -- the raw determinant is `Dval`
  have hDeq : (∑ i, normSq (g0 i)) * (∑ i, normSq (g1 i)) -
      normSq (∑ i, g0 i * starRingEnd ℂ (g1 i)) = Dval c w := by
    rw [Dval_eq]
    have hC : ∑ i, c i = ∑ i, normSq (g0 i) + ∑ i, normSq (g1 i) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hwt i]; rfl
    have hV : ∑ i, c i • w i = ∑ i, bvec (g i) := by
      refine Finset.sum_congr rfl fun i _ => (hbv i).symm
    rw [hC, hV, dot3]
    simp only [Finset.sum_apply, bvec_apply0, bvec_apply1, bvec_apply2]
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have e1 : ∑ i, ((g0 i).re * (g1 i).im - (g0 i).im * (g1 i).re) =
        -∑ i, ((g0 i).re * -(g1 i).im + (g0 i).im * (g1 i).re) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    have e0 : ∑ i, ((g0 i).re * (g1 i).re + (g0 i).im * (g1 i).im) =
        ∑ i, ((g0 i).re * (g1 i).re - (g0 i).im * -(g1 i).im) := by
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    have e2 : ∑ i, ((g0 i).re ^ 2 + (g0 i).im ^ 2 - ((g1 i).re ^ 2 + (g1 i).im ^ 2)) =
        ∑ i, ((g0 i).re * (g0 i).re + (g0 i).im * (g0 i).im) -
          ∑ i, ((g1 i).re * (g1 i).re + (g1 i).im * (g1 i).im) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [e0, e1, e2]
    ring
  obtain ⟨F, hF, hmin⟩ := whiten_raw g0 g1 (by rw [hDeq]; exact hD)
  refine ⟨F, hF, fun i j => ?_⟩
  rw [hmin, hrd, hDeq]

end Symmetry2n
