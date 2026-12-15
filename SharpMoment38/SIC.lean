module

public import SharpMoment38.Main

/-!
# The Hesse SIC and the extremal frames

The nine vectors `(0, 1, -ωʲ)/√2` (`ω² + ω + 1 = 0`) and their cyclic coordinate shifts
form a SIC in `ℂ³`.  All their entries lie in `ℤ[ω]`; we encode `a + bω` as the pair
`(a, b) : ℤ × ℤ`, compute the finitely many needed integers by `decide` (kernel
evaluation, no `native_decide`), and transfer to `ℂ` through `(a, b) ↦ a + bω`.

* `Phi9 = V/√3` is a Parseval frame with `∑ q_T² = 1/72`;
* deleting `(0, 1, -1)/√2` and whitening gives a Parseval frame `Phi8` with
  `∑ q_T² = 1/48`, which is a whitened SIC deletion.
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset ComplexConjugate

/-! ### Eisenstein integers as pairs -/

/-- Sum in `ℤ[ω]`. -/
def eadd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
/-- Difference in `ℤ[ω]`. -/
def esub (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 - y.1, x.2 - y.2)
/-- Product in `ℤ[ω]`, using `ω² = -1 - ω`. -/
def emul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
/-- Complex conjugation in `ℤ[ω]`: `a + bω ↦ (a - b) - bω`. -/
def econj (x : ℤ × ℤ) : ℤ × ℤ := (x.1 - x.2, -x.2)
/-- The norm `|a + bω|² = a² - ab + b²`. -/
def enorm (x : ℤ × ℤ) : ℤ := x.1 * x.1 - x.1 * x.2 + x.2 * x.2

/-- Determinant over `ℤ[ω]` (same formula as `detv`). -/
def detE (a b c : Fin 3 → ℤ × ℤ) : ℤ × ℤ :=
  eadd (esub (emul (a 0) (esub (emul (b 1) (c 2)) (emul (c 1) (b 2))))
    (emul (b 0) (esub (emul (a 1) (c 2)) (emul (c 1) (a 2)))))
    (emul (c 0) (esub (emul (a 1) (b 2)) (emul (b 1) (a 2))))

/-- Hermitian inner product over `ℤ[ω]`. -/
def ipE (a b : Fin 3 → ℤ × ℤ) : ℤ × ℤ := ∑ r, emul (econj (a r)) (b r)

/-- The Hesse SIC, unnormalised (each vector has squared norm `2`). -/
def hv : Fin 9 → Fin 3 → ℤ × ℤ :=
  ![![(0, 0), (1, 0), (-1, 0)], ![(0, 0), (1, 0), (0, -1)], ![(0, 0), (1, 0), (1, 1)],
    ![(-1, 0), (0, 0), (1, 0)], ![(0, -1), (0, 0), (1, 0)], ![(1, 1), (0, 0), (1, 0)],
    ![(1, 0), (-1, 0), (0, 0)], ![(1, 0), (0, -1), (0, 0)], ![(1, 0), (1, 1), (0, 0)]]

/-- `∑ vᵢ vᵢ*` over the eight vectors other than `v₀ = (0, 1, -1)`. -/
def G8 : Fin 3 → Fin 3 → ℤ × ℤ :=
  ![![(6, 0), (0, 0), (0, 0)], ![(0, 0), (5, 0), (1, 0)], ![(0, 0), (1, 0), (5, 0)]]

/-! ### Finite computations (kernel `decide`) -/

theorem hv_ip_self : ∀ i, ipE (hv i) (hv i) = (2, 0) := by decide

theorem hv_ip_ne : ∀ i j, i ≠ j → enorm (ipE (hv i) (hv j)) = 1 := by decide

theorem hv_frame9 : ∀ r t,
    ∑ i : Fin 9, emul (hv i r) (econj (hv i t)) = if r = t then (6, 0) else (0, 0) := by
  decide

theorem hv_frame8 : ∀ r t,
    ∑ j : Fin 8, emul (hv j.succ r) (econj (hv j.succ t)) = G8 r t := by
  decide

set_option maxRecDepth 100000 in
theorem hv_sum9 : ∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
    enorm (detE (hv i) (hv j) (hv k)) ^ 2 = 3888 := by
  decide

set_option maxRecDepth 100000 in
theorem hv_sum8 : ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
    enorm (detE (hv i.succ) (hv j.succ) (hv k.succ)) ^ 2 = 2592 := by
  decide

/-! ### Transfer to `ℂ` -/

/-- A primitive cube root of unity. -/
noncomputable def om : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma om_sq : om ^ 2 + om + 1 = 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [om, sq, Complex.mul_re]
    linear_combination (-1 / 4 : ℝ) * h3
  · simp [om, sq, Complex.mul_im]
    ring

lemma om_conj : conj om = -1 - om := by
  apply Complex.ext <;> simp [om] <;> norm_num

/-- The embedding `ℤ[ω] → ℂ`. -/
noncomputable def ef (x : ℤ × ℤ) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * om

lemma ef_add (x y : ℤ × ℤ) : ef (eadd x y) = ef x + ef y := by
  simp only [ef, eadd]; push_cast; ring

lemma ef_sub (x y : ℤ × ℤ) : ef (esub x y) = ef x - ef y := by
  simp only [ef, esub]; push_cast; ring

lemma ef_mul (x y : ℤ × ℤ) : ef (emul x y) = ef x * ef y := by
  simp only [ef, emul]; push_cast
  linear_combination (-(x.2 : ℂ) * (y.2 : ℂ)) * om_sq

lemma ef_conj (x : ℤ × ℤ) : conj (ef x) = ef (econj x) := by
  simp only [ef, econj, map_add, map_mul, map_intCast, om_conj]; push_cast; ring

lemma ef_sum {ι : Type*} [Fintype ι] (g : ι → ℤ × ℤ) : ef (∑ i, g i) = ∑ i, ef (g i) := by
  simp only [ef, Prod.fst_sum, Prod.snd_sum]; push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]

lemma normSq_ef (x : ℤ × ℤ) : Complex.normSq (ef x) = (enorm x : ℝ) := by
  have h : ((Complex.normSq (ef x) : ℝ) : ℂ) = ((enorm x : ℤ) : ℂ) := by
    rw [← Complex.mul_conj, ef_conj, ← ef_mul]
    simp only [ef, emul, econj, enorm]; push_cast; ring
  exact_mod_cast h

lemma detv_ef (a b c : Fin 3 → ℤ × ℤ) :
    detv (fun r => ef (a r)) (fun r => ef (b r)) (fun r => ef (c r)) = ef (detE a b c) := by
  simp only [detE, ef_add, ef_sub, ef_mul, detv]

lemma dd_ef (a b c : Fin 3 → ℤ × ℤ) :
    dd (fun r => ef (a r)) (fun r => ef (b r)) (fun r => ef (c r)) = enorm (detE a b c) := by
  rw [dd, detv_ef, normSq_ef]

/-! ### The SIC -/

/-- `1/√2`. -/
noncomputable def cs : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

lemma cs_conj : conj cs = cs := Complex.conj_ofReal _

lemma cs_mul_self : cs * cs = 1 / 2 := by
  rw [cs, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast; norm_num

lemma normSq_cs : Complex.normSq cs = 1 / 2 := by
  rw [cs, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The Hesse SIC in `ℂ³` (unit vectors). -/
noncomputable def hsic : Fin 9 → Fin 3 → ℂ := fun i r => cs * ef (hv i r)

lemma hsic_eq_smul (i : Fin 9) : hsic i = cs • (fun r => ef (hv i r)) := by
  funext r; simp [hsic]

lemma ip_hsic (i j : Fin 9) :
    star (hsic i) ⬝ᵥ hsic j = (1 / 2 : ℂ) * ef (ipE (hv i) (hv j)) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, hsic, map_mul, cs_conj, ipE, ef_sum,
    ef_mul, ← ef_conj]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  linear_combination (conj (ef (hv i r)) * ef (hv j r)) * cs_mul_self

lemma normSq_half : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal]
  norm_num

theorem hsic_isSIC : IsSIC hsic := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [ip_hsic, hv_ip_self i]; simp [ef]
  · rw [ip_hsic, Complex.normSq_mul, normSq_half, normSq_ef, hv_ip_ne i j hij]
    norm_num

/-- Frame sums of the SIC vectors, via `ℤ[ω]`. -/
lemma frame_ef {ι : Type*} [Fintype ι] (v : ι → Fin 3 → ℤ × ℤ) (r t : Fin 3) :
    ∑ j, cs * ef (v j r) * conj (cs * ef (v j t)) =
      (1 / 2 : ℂ) * ef (∑ j, emul (v j r) (econj (v j t))) := by
  simp only [ef_sum, ef_mul, ← ef_conj, map_mul, cs_conj]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination (ef (v j r) * conj (ef (v j t))) * cs_mul_self

/-! ### Nine columns: `V/√3` -/

/-- `1/√3`. -/
noncomputable def cs3 : ℂ := (((Real.sqrt 3)⁻¹ : ℝ) : ℂ)

lemma cs3_conj : conj cs3 = cs3 := Complex.conj_ofReal _

lemma cs3_mul_self : cs3 * cs3 = 1 / 3 := by
  rw [cs3, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast; norm_num

lemma normSq_cs3 : Complex.normSq cs3 = 1 / 3 := by
  rw [cs3, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The Parseval frame `V/√3` with nine columns. -/
noncomputable def Phi9 : Matrix (Fin 3) (Fin 9) ℂ := Matrix.of fun r i => cs3 * hsic i r

theorem Phi9_parseval : IsParseval Phi9 := by
  ext a c
  have h := frame_ef hv a c
  rw [hv_frame9] at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Phi9, Matrix.of_apply,
    RCLike.star_def, map_mul, cs3_conj]
  have e : ∑ i, cs3 * hsic i a * (cs3 * conj (hsic i c)) =
      cs3 * cs3 * ∑ i, cs * ef (hv i a) * conj (cs * ef (hv i c)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [hsic]; ring
  rw [e, h, cs3_mul_self]
  by_cases hac : a = c
  · subst hac; simp [ef, Matrix.one_apply]; norm_num
  · simp [hac, ef, Matrix.one_apply]

lemma cols_Phi9 (i : Fin 9) : cols Phi9 i = (cs3 * cs) • (fun r => ef (hv i r)) := by
  funext r; simp [cols, Phi9, hsic, mul_assoc]

theorem D4_Phi9 : D4 (cols Phi9) = 1 / 12 := by
  have hn : Complex.normSq (cs3 * cs) = 1 / 6 := by
    rw [Complex.normSq_mul, normSq_cs3, normSq_cs]; norm_num
  have h' : (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
      ((enorm (detE (hv i) (hv j) (hv k)) ^ 2 : ℤ) : ℝ)) = 3888 := by
    exact_mod_cast hv_sum9
  calc D4 (cols Phi9) = ∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        (1 / 46656 : ℝ) * ((enorm (detE (hv i) (hv j) (hv k)) ^ 2 : ℤ) : ℝ) := by
        unfold D4
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        rw [cols_Phi9, cols_Phi9, cols_Phi9, dd_smul, dd_ef, hn]; push_cast; ring
    _ = 1 / 12 := by simp only [← Finset.mul_sum]; rw [h']; norm_num

theorem moment2_Phi9 : moment2 Phi9 = 1 / 72 := by
  have h := six_mul_moment2 Phi9
  rw [D4_Phi9] at h
  linarith

/-! ### Eight columns: delete `v₀` and whiten -/

/-- `1/√3` and `1/√2` as reals. -/
noncomputable def pr : ℝ := (Real.sqrt 3)⁻¹
noncomputable def qr : ℝ := (Real.sqrt 2)⁻¹

lemma pr_sq : pr ^ 2 = 1 / 3 := by
  rw [pr, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma qr_sq : qr ^ 2 = 1 / 2 := by
  rw [qr, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The whitening matrix `(3I - v₀v₀*)^{-1/2}`. -/
noncomputable def A8 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(pr : ℂ), 0, 0; 0, (((pr + qr) / 2 : ℝ) : ℂ), (((pr - qr) / 2 : ℝ) : ℂ);
     0, (((pr - qr) / 2 : ℝ) : ℂ), (((pr + qr) / 2 : ℝ) : ℂ)]

/-- The eight remaining SIC vectors as columns. -/
noncomputable def W8 : Matrix (Fin 3) (Fin 8) ℂ := Matrix.of fun r j => hsic j.succ r

/-- The whitened deletion. -/
noncomputable def Phi8 : Matrix (Fin 3) (Fin 8) ℂ := A8 * W8

lemma W8_gram : W8 * W8ᴴ = Matrix.of fun r t => (1 / 2 : ℂ) * ef (G8 r t) := by
  ext r t
  have h := frame_ef (fun j : Fin 8 => hv j.succ) r t
  rw [hv_frame8] at h
  rw [Matrix.of_apply, ← h]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W8, Matrix.of_apply,
    RCLike.star_def, hsic]

theorem Phi8_parseval : IsParseval Phi8 := by
  have hp : (pr : ℂ) ^ 2 = 1 / 3 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) pr_sq; push_cast at this; exact this
  have hq : (qr : ℂ) ^ 2 = 1 / 2 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) qr_sq; push_cast at this; exact this
  unfold IsParseval Phi8
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W8, W8_gram]
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [A8, G8, ef, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
      Matrix.one_apply, map_ofNat]
  · linear_combination 3 * hp
  · linear_combination (3 / 2 : ℂ) * hp + hq
  · linear_combination (3 / 2 : ℂ) * hp - hq
  · linear_combination (3 / 2 : ℂ) * hp - hq
  · linear_combination (3 / 2 : ℂ) * hp + hq

theorem Phi8_deletion : IsWhitenedSICDeletion Phi8 := by
  refine ⟨hsic, hsic_isSIC, Fin.succEmb 8, A8, fun j => ?_⟩
  funext r
  simp [Phi8, W8, Matrix.mul_apply, Matrix.mulVec, dotProduct]

lemma normSq_det_A8 : Complex.normSq A8.det = 1 / 18 := by
  have hdet : A8.det = (((pr ^ 2 * qr : ℝ)) : ℂ) := by
    simp [A8, Matrix.det_fin_three]
    ring
  rw [hdet, Complex.normSq_ofReal]
  linear_combination (pr ^ 2 * qr ^ 2 + 1 / 3 * qr ^ 2) * pr_sq + (1 / 9 : ℝ) * qr_sq

theorem D4_Phi8 : D4 (cols Phi8) = 1 / 8 := by
  have hc : cols Phi8 = fun j => A8 *ᵥ hsic j.succ := by
    funext j r
    simp [cols, Phi8, W8, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h' : (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
      ((enorm (detE (hv i.succ) (hv j.succ) (hv k.succ)) ^ 2 : ℤ) : ℝ)) = 2592 := by
    exact_mod_cast hv_sum8
  have hW : D4 (fun j : Fin 8 => hsic j.succ) = 81 / 2 := by
    calc D4 (fun j : Fin 8 => hsic j.succ) = ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
          (1 / 64 : ℝ) * ((enorm (detE (hv i.succ) (hv j.succ) (hv k.succ)) ^ 2 : ℤ) : ℝ) := by
          unfold D4
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => ?_
          show dd (hsic i.succ) (hsic j.succ) (hsic k.succ) ^ 2 = _
          rw [hsic_eq_smul, hsic_eq_smul, hsic_eq_smul, dd_smul, dd_ef, normSq_cs]
          push_cast; ring
      _ = 81 / 2 := by simp only [← Finset.mul_sum]; rw [h']; norm_num
  rw [hc, D4_mulVec, normSq_det_A8, hW]
  norm_num

theorem moment2_Phi8 : moment2 Phi8 = 1 / 48 := by
  have h := six_mul_moment2 Phi8
  rw [D4_Phi8] at h
  linarith

end SharpMoment38
