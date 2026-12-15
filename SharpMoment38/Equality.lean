module

public import SharpMoment38.Main
public import SharpMoment38.Recon

/-!
# The equality case

If a Parseval frame attains `∑ q_T² = 1/48`, every inequality in the proof of the lower
bound is an equality: the balancing value is `S = 9/8`, all balanced columns have
`‖yᵢ‖² = 3/8`, the high-energy case is excluded (it is strict), and the low-energy equality
pins the frame tensor to `F₀(2/9, k)`.  The reconstruction in `Recon.lean` then exhibits
the columns as a linear image of eight vectors of a SIC.  Together with
`moment2_of_whitened` this proves `SharpMomentEquality`.
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset ComplexConjugate

theorem whitened_of_D4 (Φ : Matrix (Fin 3) (Fin 8) ℂ) (hΦ : IsParseval Φ)
    (hD : D4 (cols Φ) = 1 / 8) : IsWhitenedSICDeletion Φ := by
  have hx := (isParseval_cols_iff Φ).1 hΦ
  obtain ⟨L, hdet, hL⟩ := exists_minimizer hx
  have hbal := balanced_of_min hx hdet hL
  have hS98 := Sf_ge hx hdet
  set x := cols Φ with hxdef
  set S := Sf x L with hSdef
  have hSpos : 0 < S := by linarith
  set y : Fin 8 → Fin 3 → ℂ := fun i => L *ᵥ x i with hy
  set A : Fin 8 → ℝ := fun i => nsq (y i) with hA
  have hA0 : ∀ i, 0 ≤ A i := fun i => nsq_nonneg _
  set u : Fin 8 → Fin 3 → ℂ := fun i =>
    if A i = 0 then Pi.single 0 1 else (((Real.sqrt (A i))⁻¹ : ℝ) : ℂ) • y i with hu
  set w : Fin 8 → ℝ := fun i => 3 * A i ^ 2 / S with hw
  have hyu : ∀ i, y i = ((Real.sqrt (A i) : ℝ) : ℂ) • u i := by
    intro i
    by_cases h : A i = 0
    · have : y i = 0 := eq_zero_of_nsq h
      rw [this, h]; simp
    · have hpos : 0 < A i := lt_of_le_of_ne (hA0 i) (Ne.symm h)
      simp only [hu, if_neg h, smul_smul]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne']
      simp
  have hnu : ∀ i, nsq (u i) = 1 := by
    intro i
    by_cases h : A i = 0
    · simp only [hu, if_pos h]; exact nsq_single
    · have hpos : 0 < A i := lt_of_le_of_ne (hA0 i) (Ne.symm h)
      simp only [hu, if_neg h]
      rw [nsq_smul, Complex.normSq_ofReal]
      have e : nsq (y i) = A i := rfl
      rw [e, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hw0 : ∀ i, 0 ≤ w i := fun i => div_nonneg (by positivity) hSpos.le
  have hT : WTight w u := by
    intro a c
    have hb := hbal a c
    have key : ∀ i, (w i : ℂ) * u i a * conj (u i c) =
        ((3 / S : ℝ) : ℂ) * ((nsq (L *ᵥ x i) : ℂ) * (L *ᵥ x i) a * conj ((L *ᵥ x i) c)) := by
      intro i
      have e : L *ᵥ x i = ((Real.sqrt (A i) : ℝ) : ℂ) • u i := hyu i
      have eA : nsq (L *ᵥ x i) = A i := rfl
      rw [eA, e]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
      by_cases h : A i = 0
      · simp [hw, h]
      · have hpos : 0 < A i := lt_of_le_of_ne (hA0 i) (Ne.symm h)
        have hs : ((Real.sqrt (A i) : ℝ) : ℂ) * ((Real.sqrt (A i) : ℝ) : ℂ) = (A i : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
        simp only [hw]
        push_cast
        linear_combination (-(3 / (S : ℂ)) * (A i : ℂ) * u i a * conj (u i c)) * hs
    rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, hb, ← mul_assoc,
      ← Complex.ofReal_mul, show (3 / S) * (S / 3) = (1 : ℝ) by field_simp,
      Complex.ofReal_one, one_mul]
  have hD4y : D4 y = (S / 3) ^ 3 * Ycore w u := by
    simp only [D4, Ycore, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [hyu i, hyu j, hyu k, dd_smul]
    simp only [Complex.normSq_ofReal, hw]
    rw [Real.mul_self_sqrt (hA0 i), Real.mul_self_sqrt (hA0 j), Real.mul_self_sqrt (hA0 k)]
    field_simp
  have hD4x : D4 x = D4 y := by
    have h := D4_mulVec L x
    rw [hdet, map_one, one_pow, one_mul] at h
    exact h.symm
  have hY := core hw0 hT hnu
  have hprod : (S / 3) ^ 3 * Ycore w u = 1 / 8 := by rw [← hD4y, ← hD4x, hD]
  have hS3 : (3 / 8 : ℝ) ^ 3 ≤ (S / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  -- `Y = 64/27`
  have hYle : Ycore w u ≤ 64 / 27 := by
    have := mul_le_mul_of_nonneg_right hS3 (by linarith : (0:ℝ) ≤ Ycore w u)
    nlinarith
  -- `S = 9/8`
  have hSle : S ≤ 9 / 8 := by
    by_contra hcon
    push Not at hcon
    have h1 : (3 / 8 : ℝ) ^ 3 < (S / 3) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have h2 := mul_lt_mul_of_pos_right h1 (by linarith : (0:ℝ) < Ycore w u)
    nlinarith
  have hS : S = 9 / 8 := le_antisymm hSle hS98
  -- all `‖yᵢ‖² = 3/8`
  have hsumA : ∑ i, A i = ∑ a, ∑ b, Complex.normSq (L a b) := sum_nsq_mulVec hx L
  have h3 := frob_ge_three hdet
  have hSA : S = ∑ i, A i ^ 2 := rfl
  have hcs := sum_sq_le_eight (f := A)
  have hsum3 : ∑ i, A i = 3 := by nlinarith
  have hA : ∀ i, A i = 3 / 8 := by
    have hz : ∑ i, (A i - 3 / 8) ^ 2 = 0 := by
      have e : ∀ i, (A i - 3 / 8) ^ 2 = A i ^ 2 - 3 / 4 * A i + 9 / 64 := fun i => by ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hSA,
        hsum3, hS]
      simp; norm_num
    intro i
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (A i - 3 / 8))).1 hz i
      (Finset.mem_univ i)
    nlinarith [sq_nonneg (A i - 3 / 8)]
  have hw : w = fun _ => (3 / 8 : ℝ) := by
    funext i
    simp only [hw, hA i, hS]
    norm_num
  -- low energy
  have hE : EE w u ≤ 17 / 10 := by
    by_contra hcon
    push Not at hcon
    have := high_energy_lt hw0 hT hnu hcon.le
    linarith
  obtain ⟨M, hM1, hM2, k0, k1, hg, hk, hF⟩ := low_energy_eq hw0 hT hnu hE hYle
  set u' : Fin 8 → Fin 3 → ℂ := fun i => M *ᵥ u i with hu'
  have hT' : WTight (fun _ : Fin 8 => (3 / 8 : ℝ)) u' := by
    have h := WTight_mulVec M hM2 hT
    rw [hw] at h
    exact h
  have hnu' : ∀ i, nsq (u' i) = 1 := fun i => by rw [hu', nsq_mulVec M hM1, hnu i]
  have hF' : Ften (fun _ : Fin 8 => (3 / 8 : ℝ)) u' = F0t ((2 / 9 : ℝ) : ℂ) (k0 : ℂ) (k1 : ℂ) := by
    rw [← hF, hw]
  have hsic := recon_isSIC hg hk u' hT' hnu' hF'
  -- the linear map
  have hLu : IsUnit L.det := by rw [hdet]; exact isUnit_one
  set c : ℂ := ((Real.sqrt (3 / 8) : ℝ) : ℂ) with hc
  set Dinv : Matrix (Fin 3) (Fin 3) ℂ := diagonal fun a => ((dK k0 k1 a)⁻¹ : ℂ) with hDinv
  refine ⟨vrec k0 k1 u', hsic, Fin.castSuccEmb, c • (L⁻¹ * star M * Dinv), fun j => ?_⟩
  have hdK : ∀ a, (dK k0 k1 a : ℂ) ≠ 0 := fun a => by
    have : 0 < dK k0 k1 a := Real.sqrt_pos.2 (eK_pos hg hk a)
    exact_mod_cast this.ne'
  have h1 : Dinv *ᵥ vrec k0 k1 u' (Fin.castSuccEmb j) = u' j := by
    funext a
    rw [show Fin.castSuccEmb j = Fin.castSucc j from rfl, vrec_castSucc, hDinv,
      Matrix.mulVec_diagonal]
    field_simp [hdK a]
  have h2 : star M *ᵥ u' j = u j := by
    rw [hu', Matrix.mulVec_mulVec, hM1, Matrix.one_mulVec]
  have h3 : c • u j = y j := by
    rw [hyu j, hA j]
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, h2,
    ← Matrix.mulVec_smul, h3, hy]
  simp only
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hLu, Matrix.one_mulVec]
  rfl

/-- **Theorem 1 (equality, "only if").** -/
theorem whitened_of_moment (Φ : Matrix (Fin 3) (Fin 8) ℂ) (hΦ : IsParseval Φ)
    (h : moment2 Φ = 1 / 48) : IsWhitenedSICDeletion Φ := by
  have h6 := six_mul_moment2 Φ
  exact whitened_of_D4 Φ hΦ (by rw [← h6, h]; norm_num)

/-- **Theorem 1 (equality case).** -/
theorem sharpMomentEquality : SharpMomentEquality := fun Φ hΦ =>
  ⟨whitened_of_moment Φ hΦ, moment2_of_whitened Φ hΦ⟩

end SharpMoment38
