module

public import SharpMoment38.HighEnergy
public import SharpMoment38.LowEnergy
public import SharpMoment38.Balance
public import SharpMoment38.Moment

/-!
# The lower bound `∑ q_T² ≥ 1/48`

Balance the frame (`yᵢ = L xᵢ` with `L` a minimiser of `∑ ‖L xᵢ‖⁴` over `det L = 1`),
normalise to unit vectors `uᵢ` with weights `wᵢ = 3 ‖yᵢ‖⁴ / S`, and apply the core
inequality `Y ≥ 64/27` (high- or low-energy case).
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset ComplexConjugate

/-- The core inequality: for eight unit vectors in a weighted tight frame, `Y ≥ 64/27`. -/
theorem core {w : Fin 8 → ℝ} {u : Fin 8 → Fin 3 → ℂ} (hw : ∀ i, 0 ≤ w i)
    (hT : WTight w u) (hu : ∀ i, nsq (u i) = 1) : 64 / 27 ≤ Ycore w u := by
  rcases le_total (17 / 10 : ℝ) (EE w u) with h | h
  · exact high_energy hw hT hu h
  · exact low_energy hw hT hu h

lemma detv_smul (c1 c2 c3 : ℂ) (a b c : Fin 3 → ℂ) :
    detv (c1 • a) (c2 • b) (c3 • c) = c1 * c2 * c3 * detv a b c := by
  simp only [detv, Pi.smul_apply, smul_eq_mul]; ring

lemma dd_smul (c1 c2 c3 : ℂ) (a b c : Fin 3 → ℂ) :
    dd (c1 • a) (c2 • b) (c3 • c) =
      Complex.normSq c1 * Complex.normSq c2 * Complex.normSq c3 * dd a b c := by
  rw [dd, detv_smul, dd]; simp only [map_mul]

lemma nsq_smul (c : ℂ) (v : Fin 3 → ℂ) : nsq (c • v) = Complex.normSq c * nsq v := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]

lemma eq_zero_of_nsq {v : Fin 3 → ℂ} (h : nsq v = 0) : v = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Complex.normSq_nonneg (v a))).1 h
  funext a; exact Complex.normSq_eq_zero.1 (this a (Finset.mem_univ a))

lemma nsq_single : nsq (Pi.single 0 1 : Fin 3 → ℂ) = 1 := by
  simp [nsq, Fin.sum_univ_three, Pi.single_apply]

/-- `6 ∑ q_T² = D₄ ≥ 1/8` for every Parseval frame with 3 rows and 8 columns. -/
theorem D4_ge (Φ : Matrix (Fin 3) (Fin 8) ℂ) (hΦ : IsParseval Φ) : 1 / 8 ≤ D4 (cols Φ) := by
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
  have hS3 : (3 / 8 : ℝ) ^ 3 ≤ (S / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  rw [hD4x, hD4y]
  calc (1 : ℝ) / 8 = (3 / 8) ^ 3 * (64 / 27) := by norm_num
    _ ≤ (S / 3) ^ 3 * Ycore w u :=
      mul_le_mul hS3 hY (by norm_num) (pow_nonneg (by linarith) 3)

/-- **Theorem 1 (lower bound).** -/
theorem sharpMomentLowerBound : SharpMomentLowerBound := by
  intro Φ hΦ
  have h6 := six_mul_moment2 Φ
  have h := D4_ge Φ hΦ
  linarith

end SharpMoment38
