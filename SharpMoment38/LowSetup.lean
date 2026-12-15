module

public import SharpMoment38.LowStruct
public import SharpMoment38.Frame
public import SharpMoment38.Spectral

/-!
# Low-energy case, part 1: the auxiliary Hermitian matrix and unitary invariance

Eight unit vectors impose eight real linear conditions `uᵢ* H uᵢ = 0` on the nine-dimensional
real space of Hermitian `3 × 3` matrices, so a nonzero such `H` exists.  Diagonalizing it by a
unitary change of basis, which preserves all the frame quantities, reduces to diagonal `H`.
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset ComplexConjugate

/-! ### A three-dimensional projection identity -/

/-- `d = (1,1,1) × h` up to sign. -/
def dv {K : Type*} [Ring K] (h : Fin 3 → K) : Fin 3 → K := ![h 1 - h 2, h 2 - h 0, h 0 - h 1]

/-- If `r ⊥ (1,1,1)` and `r ⊥ h` then `|d|² r = ⟨d, r⟩ d`. -/
lemma proj3 {K : Type*} [CommRing K] (h r : Fin 3 → K) (hS : ∑ b, r b = 0)
    (hP : ∑ b, h b * r b = 0) (a : Fin 3) :
    (∑ b, dv h b ^ 2) * r a = (∑ b, dv h b * r b) * dv h a := by
  simp only [Fin.sum_univ_three] at hS hP ⊢
  fin_cases a <;> simp [dv]
  · linear_combination ((h 2 - h 0) * h 2 - (h 0 - h 1) * h 1) * hS +
      ((h 0 - h 1) - (h 2 - h 0)) * hP
  · linear_combination ((h 0 - h 1) * h 0 - (h 1 - h 2) * h 2) * hS +
      ((h 1 - h 2) - (h 0 - h 1)) * hP
  · linear_combination ((h 1 - h 2) * h 1 - (h 2 - h 0) * h 0) * hS +
      ((h 2 - h 0) - (h 1 - h 2)) * hP

/-! ### Hermitian matrices with prescribed zero quadratic forms -/

/-- Hermitian `3 × 3` matrices parametrized by nine real numbers. -/
noncomputable def Hpar (t : Fin 9 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(t 0 : ℂ), t 3 + t 4 * Complex.I, t 5 + t 6 * Complex.I;
     t 3 - t 4 * Complex.I, t 1, t 7 + t 8 * Complex.I;
     t 5 - t 6 * Complex.I, t 7 - t 8 * Complex.I, t 2]

/-- The real coefficients of `x* Hpar(t) x` as a linear form in `t`. -/
noncomputable def qcoef (x : Fin 3 → ℂ) : Fin 9 → ℝ :=
  ![Complex.normSq (x 0), Complex.normSq (x 1), Complex.normSq (x 2),
    2 * (conj (x 0) * x 1).re, -2 * (conj (x 0) * x 1).im,
    2 * (conj (x 0) * x 2).re, -2 * (conj (x 0) * x 2).im,
    2 * (conj (x 1) * x 2).re, -2 * (conj (x 1) * x 2).im]

lemma Hpar_quad (t : Fin 9 → ℝ) (x : Fin 3 → ℂ) :
    star x ⬝ᵥ (Hpar t *ᵥ x) = ((∑ s, qcoef x s * t s : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [Hpar, qcoef, dotProduct, mulVec, Fin.sum_univ_succ, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im] <;> ring

lemma Hpar_isHermitian (t : Fin 9 → ℝ) : (Hpar t).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hpar, Matrix.conjTranspose_apply, Complex.ext_iff]

lemma Hpar_eq_zero {t : Fin 9 → ℝ} (h : Hpar t = 0) : t = 0 := by
  have e : ∀ i j, Hpar t i j = 0 := fun i j => by rw [h]; rfl
  have e00 := e 0 0; have e11 := e 1 1; have e22 := e 2 2
  have e01 := e 0 1; have e02 := e 0 2; have e12 := e 1 2
  simp [Hpar, Complex.ext_iff] at e00 e11 e22 e01 e02 e12
  funext s
  fin_cases s <;> simp [e00, e11, e22, e01, e02, e12]

lemma exists_null_herm (u : Fin 8 → Fin 3 → ℂ) :
    ∃ t : Fin 9 → ℝ, t ≠ 0 ∧ ∀ i, star (u i) ⬝ᵥ (Hpar t *ᵥ u i) = 0 := by
  let M : Matrix (Fin 9) (Fin 9) ℝ := fun i s =>
    if h : (i : ℕ) < 8 then qcoef (u ⟨i, h⟩) s else 0
  have hdet : M.det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero 8
    intro s
    simp [M]
  obtain ⟨t, ht, hMt⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨t, ht, fun i => ?_⟩
  rw [Hpar_quad]
  have := congrFun hMt (Fin.castSucc i)
  simp only [Matrix.mulVec, dotProduct, M, Fin.coe_castSucc, Fin.is_lt, dif_pos,
    Pi.zero_apply] at this
  simp only [Fin.eta] at this
  exact_mod_cast this

/-! ### Unitary invariance -/

section Unitary

variable (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : star M * M = 1)
include hM

lemma ip_mulVec (a b : Fin 3 → ℂ) : ip (M *ᵥ a) (M *ᵥ b) = ip a b := by
  have hip : ∀ x y : Fin 3 → ℂ, ip x y = star x ⬝ᵥ y := by
    intro x y; simp [ip, dotProduct]
  rw [hip, hip, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have : Mᴴ * M = 1 := hM
  rw [this, Matrix.one_mulVec]

lemma hh_mulVec (a b : Fin 3 → ℂ) : hh (M *ᵥ a) (M *ᵥ b) = hh a b := by
  simp [hh, ip_mulVec M hM]

lemma nsq_mulVec (a : Fin 3 → ℂ) : nsq (M *ᵥ a) = nsq a := by
  have h := hh_mulVec M hM a a
  rw [hh_self, hh_self] at h
  exact (pow_left_inj₀ (nsq_nonneg _) (nsq_nonneg _) two_ne_zero).1 h

lemma normSq_det_unitary : Complex.normSq M.det = 1 := by
  have h1 : (star M * M).det = 1 := by rw [hM, Matrix.det_one]
  rw [Matrix.det_mul] at h1
  have h2 : (star M).det = conj M.det := by
    rw [show star M = Mᴴ from rfl, Matrix.det_conjTranspose]; rfl
  rw [h2] at h1
  have h3 : ((Complex.normSq M.det : ℝ) : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self]; exact h1
  exact_mod_cast h3

end Unitary

section Transfer

variable {n : ℕ} {w : Fin n → ℝ} {u : Fin n → Fin 3 → ℂ}
variable (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : star M * M = 1) (hM' : M * star M = 1)

include hM' in
lemma WTight_mulVec (hT : WTight w u) : WTight w (fun i => M *ᵥ u i) := by
  intro a c
  have h := frame_quad hT (fun r s => M a r * conj (M c s))
  have e : ∑ i, (w i : ℂ) * (M *ᵥ u i) a * conj ((M *ᵥ u i) c) =
      ∑ i, (w i : ℂ) * ∑ r, ∑ s, M a r * conj (M c s) * u i r * conj (u i s) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [e, h]
  have := congrFun (congrFun hM' a) c
  rw [Matrix.mul_apply] at this
  simpa [Matrix.star_apply, Matrix.one_apply] using this

include hM in
lemma Ycore_mulVec : Ycore w (fun i => M *ᵥ u i) = Ycore w u := by
  simp [Ycore, dd_mulVec, normSq_det_unitary M hM]

include hM in
lemma EE_mulVec : EE w (fun i => M *ᵥ u i) = EE w u := by
  simp [EE, ee, hh_mulVec M hM]

end Transfer

end SharpMoment38
