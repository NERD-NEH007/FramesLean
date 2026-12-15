/-
Every rotation of `ℝ³` has a fixed unit vector (its axis); a Householder reflection `hh p`
swaps a unit vector `p` with `e₃`; conjugating a rotation with axis `p` by `hh p` gives a
rotation `rotZ z` about `e₃`.
-/
module

public import Symmetry2n.RotZ
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

namespace Symmetry2n

open Matrix

lemma mul_transpose_eq_one {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) : R * Rᵀ = 1 :=
  mul_eq_one_comm.1 hR

/-- `det (R - 1) = 0` for a rotation of `ℝ³`. -/
lemma det_sub_one_eq_zero {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) (hdet : R.det = 1) :
    (R - 1).det = 0 := by
  have h1 : R - 1 = R * (1 - R)ᵀ := by
    rw [transpose_sub, transpose_one, Matrix.mul_sub, mul_one, mul_transpose_eq_one hR]
  have h2 : (R - 1).det = (1 - R).det := by
    rw [h1, det_mul, det_transpose, hdet, one_mul]
  have h3 : (1 - R).det = -(R - 1).det := by
    rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ) - R = -(R - 1) by abel, det_neg]
    norm_num
  linarith

/-- Every rotation of `ℝ³` fixes a unit vector. -/
theorem exists_axis {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) (hdet : R.det = 1) :
    ∃ p : V3, UnitV p ∧ R *ᵥ p = p := by
  obtain ⟨v, hv0, hv⟩ := (exists_mulVec_eq_zero_iff (M := R - 1)).2 (det_sub_one_eq_zero hR hdet)
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv
  have hpos : 0 < v ⬝ᵥ v := by
    rw [dot3]
    by_contra h
    push_neg at h
    apply hv0
    ext k
    fin_cases k <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  refine ⟨(√(v ⬝ᵥ v))⁻¹ • v, ?_, ?_⟩
  · unfold UnitV
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [mulVec_smul, hv]

/-- Householder reflection taking the unit vector `p` to `e₃` (and `1` if `p = e₃`). -/
noncomputable def hcoef (p : V3) : ℝ := 2 / ((p - e3) ⬝ᵥ (p - e3))

/-- Householder reflection taking the unit vector `p` to `e₃` (and `1` if `p = e₃`). -/
noncomputable def hh (p : V3) : Matrix (Fin 3) (Fin 3) ℝ := by
  classical exact
    if p = e3 then 1 else
      Matrix.of fun i j => (if i = j then 1 else 0) - hcoef p * (p - e3) i * (p - e3) j

lemma unit_ne_e3_dot {p : V3} (hp : UnitV p) (hne : p ≠ e3) : 0 < (p - e3) ⬝ᵥ (p - e3) := by
  rw [dot3]
  by_contra h
  push_neg at h
  apply hne
  have h0 : (p - e3) 0 = 0 := by nlinarith [sq_nonneg ((p - e3) 0), sq_nonneg ((p - e3) 1), sq_nonneg ((p - e3) 2)]
  have h1 : (p - e3) 1 = 0 := by nlinarith [sq_nonneg ((p - e3) 0), sq_nonneg ((p - e3) 1), sq_nonneg ((p - e3) 2)]
  have h2 : (p - e3) 2 = 0 := by nlinarith [sq_nonneg ((p - e3) 0), sq_nonneg ((p - e3) 1), sq_nonneg ((p - e3) 2)]
  ext k; fin_cases k
  · simpa [e3, sub_eq_zero] using h0
  · simpa [e3, sub_eq_zero] using h1
  · simpa [e3, sub_eq_zero] using h2

lemma hh_transpose (p : V3) : (hh p)ᵀ = hh p := by
  unfold hh
  split_ifs
  · exact transpose_one
  · ext i j; simp only [transpose_apply, of_apply]
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]; ring

lemma sub_e3_apply (p : V3) : (p - e3) 0 = p 0 ∧ (p - e3) 1 = p 1 ∧ (p - e3) 2 = p 2 - 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [e3]

lemma hcoef_mul {p : V3} (h : p ≠ e3) :
    hcoef p * (p 0 * p 0 + p 1 * p 1 + (p 2 - 1) * (p 2 - 1)) = 2 := by
  obtain ⟨d0, d1, d2⟩ := sub_e3_apply p
  have hs : (p - e3) ⬝ᵥ (p - e3) ≠ 0 := by
    intro h0
    apply h
    rw [dot3] at h0
    have q0 := mul_self_nonneg ((p - e3) 0)
    have q1 := mul_self_nonneg ((p - e3) 1)
    have q2 := mul_self_nonneg ((p - e3) 2)
    have e0 : (p - e3) 0 = 0 := mul_self_eq_zero.1 (by linarith)
    have e1 : (p - e3) 1 = 0 := mul_self_eq_zero.1 (by linarith)
    have e2 : (p - e3) 2 = 0 := mul_self_eq_zero.1 (by linarith)
    have : p - e3 = 0 := by ext k; fin_cases k <;> simp [e0, e1, e2]
    exact sub_eq_zero.1 this
  have hd : (p - e3) ⬝ᵥ (p - e3) = p 0 * p 0 + p 1 * p 1 + (p 2 - 1) * (p 2 - 1) := by
    rw [dot3, d0, d1, d2]
  rw [← hd, hcoef, div_mul_cancel₀ _ hs]

lemma hh_mul_self (p : V3) : hh p * hh p = 1 := by
  unfold hh
  split_ifs with h
  · exact one_mul 1
  · have hc := hcoef_mul h
    obtain ⟨d0, d1, d2⟩ := sub_e3_apply p
    set c := hcoef p
    ext i j
    simp only [mul_apply, of_apply, Fin.sum_univ_three, one_apply]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, d0, d1, d2, if_true, if_false, Fin.reduceEq] <;> norm_num
    · linear_combination (c * p 0 * p 0) * hc
    · linear_combination (c * p 0 * p 1) * hc
    · linear_combination (c * p 0 * (p 2 - 1)) * hc
    · linear_combination (c * p 1 * p 0) * hc
    · linear_combination (c * p 1 * p 1) * hc
    · linear_combination (c * p 1 * (p 2 - 1)) * hc
    · linear_combination (c * (p 2 - 1) * p 0) * hc
    · linear_combination (c * (p 2 - 1) * p 1) * hc
    · linear_combination (c * (p 2 - 1) * (p 2 - 1)) * hc

lemma hh_mulVec_self {p : V3} (hp : UnitV p) : hh p *ᵥ p = e3 := by
  unfold hh
  split_ifs with h
  · rw [one_mulVec, h]
  · have hc := hcoef_mul h
    rw [unitV_iff] at hp
    obtain ⟨d0, d1, d2⟩ := sub_e3_apply p
    set c := hcoef p
    have hc1 : c * (1 - p 2) = 1 := by linear_combination (1 / 2) * hc - (c / 2) * hp
    have f0 : e3 0 = 0 := by simp [e3]
    have f1 : e3 1 = 0 := by simp [e3]
    have f2 : e3 2 = 1 := by simp [e3]
    ext k
    simp only [mulVec, dotProduct, of_apply, Fin.sum_univ_three]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, d0, d1, d2, if_true, if_false, Fin.reduceEq, f0, f1, f2] <;> norm_num
    · linear_combination (-p 0) * hc1 + (-(c * p 0)) * hp
    · linear_combination (-p 1) * hc1 + (-(c * p 1)) * hp
    · linear_combination (-(p 2 - 1)) * hc1 + (-(c * (p 2 - 1))) * hp

lemma hh_mulVec_e3 {p : V3} (hp : UnitV p) : hh p *ᵥ e3 = p := by
  rw [← hh_mulVec_self hp, mulVec_mulVec, hh_mul_self, one_mulVec]

lemma hh_orth (p : V3) : (hh p)ᵀ * hh p = 1 := by rw [hh_transpose, hh_mul_self]

lemma det_hh_sq (p : V3) : (hh p).det * (hh p).det = 1 := by
  rw [← det_mul, hh_mul_self, det_one]

/-- Conjugating a rotation with axis `p` by `hh p` gives `rotZ z`, `|z| = 1`. -/
theorem conj_eq_rotZ {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) (hdet : R.det = 1)
    {p : V3} (hp : UnitV p) (hfix : R *ᵥ p = p) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧ hh p * R * hh p = rotZ z := by
  apply eq_rotZ_of_fix_e3
  · rw [transpose_mul, transpose_mul, hh_transpose]
    calc hh p * (Rᵀ * hh p) * (hh p * R * hh p) = hh p * Rᵀ * (hh p * hh p) * R * hh p := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hh_mul_self, Matrix.mul_one, Matrix.mul_assoc (hh p) Rᵀ R, hR, Matrix.mul_one, hh_mul_self]
  · rw [det_mul, det_mul, hdet]
    have := det_hh_sq p
    linarith
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hh_mulVec_e3 hp, hfix, hh_mulVec_self hp]

/-- `hh p` preserves dot products. -/
lemma hh_dot (p x y : V3) : (hh p *ᵥ x) ⬝ᵥ (hh p *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hh_orth, one_mulVec]

lemma hh_mulVec_injective (p : V3) : Function.Injective (fun x => hh p *ᵥ x) := by
  intro x y h
  have := congrArg (fun v => hh p *ᵥ v) h
  simpa [mulVec_mulVec, hh_mul_self] using this

end Symmetry2n
