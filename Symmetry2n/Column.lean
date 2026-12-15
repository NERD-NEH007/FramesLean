/-
Column identities in `ℂ²` behind the Bloch correspondence (paper, §2):
`|det(f_i, f_j)|² = a_i a_j (1 - u_i · u_j)/2`, the Parseval sums `Σ a_i = 2`, `Σ a_i u_i = 0`,
and a unit lift of every point of `S²`.
-/
module

public import Symmetry2n.Statement
public import Symmetry2n.Basic
public import Mathlib.Data.Complex.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Symmetry2n

open Matrix Finset Complex

/-- Squared norm `|α|² + |β|²` of a column. -/
noncomputable def wt (v : Fin 2 → ℂ) : ℝ := normSq (v 0) + normSq (v 1)

/-- Unnormalised Bloch vector `(2 Re(ᾱβ), 2 Im(ᾱβ), |α|² - |β|²)`. -/
noncomputable def bvec (v : Fin 2 → ℂ) : V3 :=
  ![2 * (starRingEnd ℂ (v 0) * v 1).re, 2 * (starRingEnd ℂ (v 0) * v 1).im,
    normSq (v 0) - normSq (v 1)]

lemma blochVec_eq (v : Fin 2 → ℂ) : blochVec v = (wt v)⁻¹ • bvec v := rfl

lemma wt_nonneg (v : Fin 2 → ℂ) : 0 ≤ wt v :=
  add_nonneg (normSq_nonneg _) (normSq_nonneg _)

lemma bvec_apply0 (v : Fin 2 → ℂ) :
    bvec v 0 = 2 * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) := by
  simp [bvec, Complex.mul_re]

lemma bvec_apply1 (v : Fin 2 → ℂ) :
    bvec v 1 = 2 * ((v 0).re * (v 1).im - (v 0).im * (v 1).re) := by
  simp [bvec, Complex.mul_im]; ring

lemma bvec_apply2 (v : Fin 2 → ℂ) :
    bvec v 2 = (v 0).re ^ 2 + (v 0).im ^ 2 - ((v 1).re ^ 2 + (v 1).im ^ 2) := by
  simp [bvec, Complex.normSq_apply]; ring

lemma wt_eq (v : Fin 2 → ℂ) :
    wt v = (v 0).re ^ 2 + (v 0).im ^ 2 + ((v 1).re ^ 2 + (v 1).im ^ 2) := by
  simp [wt, Complex.normSq_apply]; ring

/-- The basic identity `|det(v, w)|² = (‖v‖²‖w‖² - b(v)·b(w))/2`. -/
lemma normSq_det_eq (v w : Fin 2 → ℂ) :
    normSq (v 0 * w 1 - w 0 * v 1) = (wt v * wt w - bvec v ⬝ᵥ bvec w) / 2 := by
  rw [dot3, bvec_apply0, bvec_apply1, bvec_apply2, bvec_apply0, bvec_apply1, bvec_apply2,
    wt_eq, wt_eq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im]
  ring

lemma bvec_dot_self (v : Fin 2 → ℂ) : bvec v ⬝ᵥ bvec v = wt v ^ 2 := by
  rw [dot3, bvec_apply0, bvec_apply1, bvec_apply2, wt_eq]; ring

lemma wt_eq_zero_iff (v : Fin 2 → ℂ) : wt v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h0 : normSq (v 0) = 0 := by
      have := normSq_nonneg (v 0); have := normSq_nonneg (v 1); unfold wt at h; linarith
    have h1 : normSq (v 1) = 0 := by
      have := normSq_nonneg (v 0); have := normSq_nonneg (v 1); unfold wt at h; linarith
    rw [Complex.normSq_eq_zero] at h0 h1
    funext k; fin_cases k <;> simp [h0, h1]
  · rintro rfl; simp [wt]

lemma wt_smul_blochVec (v : Fin 2 → ℂ) : wt v • blochVec v = bvec v := by
  rw [blochVec_eq, smul_smul]
  by_cases h : wt v = 0
  · have hv : v = 0 := (wt_eq_zero_iff v).1 h
    subst hv
    funext k; fin_cases k <;> simp [bvec]
  · rw [mul_inv_cancel₀ h, one_smul]

lemma blochVec_unit {v : Fin 2 → ℂ} (hv : v ≠ 0) : UnitV (blochVec v) := by
  have h : wt v ≠ 0 := fun h => hv ((wt_eq_zero_iff v).1 h)
  unfold UnitV
  rw [blochVec_eq, smul_dotProduct, dotProduct_smul, bvec_dot_self, smul_eq_mul, smul_eq_mul]
  field_simp

/-- The Bloch reading of two columns is their squared minor. -/
lemma rd_wt_blochVec {n : ℕ} (F : Matrix (Fin 2) (Fin n) ℂ) (i j : Fin n) :
    rd (fun k => wt (fun r => F r k)) (fun k => blochVec (fun r => F r k)) i j =
      normSq (minor2 F i j) := by
  unfold rd minor2
  have key := normSq_det_eq (fun r => F r i) (fun r => F r j)
  rw [key, ← wt_smul_blochVec (fun r => F r i), ← wt_smul_blochVec (fun r => F r j),
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Entries of `F F^*`. -/
lemma mul_conjTranspose_apply {n : ℕ} (F : Matrix (Fin 2) (Fin n) ℂ) (r s : Fin 2) :
    (F * Fᴴ) r s = ∑ i, F r i * starRingEnd ℂ (F s i) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Parseval frames have `Σ ‖f_i‖² = 2`. -/
lemma sum_wt_of_parseval {n : ℕ} {F : Matrix (Fin 2) (Fin n) ℂ} (hF : IsParseval F) :
    ∑ i, wt (fun r => F r i) = 2 := by
  have h00 := congrFun (congrFun hF 0) 0
  have h11 := congrFun (congrFun hF 1) 1
  rw [mul_conjTranspose_apply] at h00 h11
  simp only [Complex.mul_conj, Matrix.one_apply_eq] at h00 h11
  rw [← Complex.ofReal_sum] at h00 h11
  have e0 : ∑ i, normSq (F 0 i) = 1 := by exact_mod_cast h00
  have e1 : ∑ i, normSq (F 1 i) = 1 := by exact_mod_cast h11
  simp only [wt, Finset.sum_add_distrib, e0, e1]; norm_num

/-- Parseval frames have `Σ a_i u_i = 0`. -/
lemma sum_bvec_of_parseval {n : ℕ} {F : Matrix (Fin 2) (Fin n) ℂ} (hF : IsParseval F) :
    ∑ i, bvec (fun r => F r i) = 0 := by
  have h00 := congrFun (congrFun hF 0) 0
  have h11 := congrFun (congrFun hF 1) 1
  have h10 := congrFun (congrFun hF 1) 0
  rw [mul_conjTranspose_apply] at h00 h11 h10
  simp only [Complex.mul_conj, Matrix.one_apply_eq] at h00 h11
  rw [Matrix.one_apply_ne (by decide)] at h10
  rw [← Complex.ofReal_sum] at h00 h11
  have e0 : ∑ i, normSq (F 0 i) = 1 := by exact_mod_cast h00
  have e1 : ∑ i, normSq (F 1 i) = 1 := by exact_mod_cast h11
  have hre := congrArg Complex.re h10
  have him := congrArg Complex.im h10
  rw [Complex.re_sum] at hre; rw [Complex.im_sum] at him
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.zero_re, Complex.zero_im] at hre him
  funext k
  rw [Finset.sum_apply]
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, bvec_apply0, Pi.zero_apply]
    rw [← Finset.mul_sum]
    have : ∑ i, ((F 0 i).re * (F 1 i).re + (F 0 i).im * (F 1 i).im) = 0 := by
      rw [← hre]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [this]; ring
  · simp only [Fin.mk_one, Fin.isValue, bvec_apply1, Pi.zero_apply]
    rw [← Finset.mul_sum]
    have : ∑ i, ((F 0 i).re * (F 1 i).im - (F 0 i).im * (F 1 i).re) = 0 := by
      rw [← him]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [this]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.zero_apply]
    have : ∀ i, bvec (fun r => F r i) 2 = normSq (F 0 i) - normSq (F 1 i) := fun i => by
      simp [bvec]
    simp only [this, Finset.sum_sub_distrib, e0, e1, sub_self]

/-! ### A unit lift of a point of the sphere -/

/-- A unit vector `v ∈ ℂ²` whose Bloch vector is `w` (for unit `w`). -/
noncomputable def liftV (w : V3) : Fin 2 → ℂ :=
  if w 2 = -1 then ![0, 1]
  else ![⟨√((1 + w 2) / 2), 0⟩,
    ⟨w 0 / (2 * √((1 + w 2) / 2)), w 1 / (2 * √((1 + w 2) / 2))⟩]

lemma liftV_spec {w : V3} (hw : UnitV w) : wt (liftV w) = 1 ∧ bvec (liftV w) = w := by
  rw [unitV_iff] at hw
  unfold liftV
  split_ifs with h
  · have hxy : w 0 ^ 2 + w 1 ^ 2 = 0 := by rw [h] at hw; linarith
    have hx : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have hy : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    refine ⟨by simp [wt], ?_⟩
    funext k; fin_cases k <;> simp [bvec, hx, hy, h]
  · have hz : -1 < w 2 := by
      rcases lt_or_eq_of_le (show -1 ≤ w 2 by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)])
        with h' | h'
      · exact h'
      · exact absurd h'.symm h
    set r := √((1 + w 2) / 2) with hr
    have hr2 : r ^ 2 = (1 + w 2) / 2 := Real.sq_sqrt (by linarith)
    have hrpos : 0 < r := Real.sqrt_pos.2 (by linarith)
    have hr0 : r ≠ 0 := hrpos.ne'
    refine ⟨?_, ?_⟩
    · rw [wt_eq]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      nlinarith [hr2, hw]
    · funext k
      fin_cases k
      · rw [show ((⟨0, by decide⟩ : Fin 3)) = 0 from rfl, bvec_apply0]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp; ring
      · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, bvec_apply1]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp; ring
      · rw [show ((⟨2, by decide⟩ : Fin 3)) = 2 from rfl, bvec_apply2]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp
        nlinarith [hr2, hw]

end Symmetry2n
