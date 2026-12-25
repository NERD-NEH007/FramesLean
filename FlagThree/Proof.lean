import FlagThree.Statement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
Proofs of the nine theorems of `FlagThree/Statement.lean`. Only the pinned definitions are used here.
-/
namespace FlagThreeProof
open Matrix FlagThree

/-! ### The cube root of unity -/

theorem sqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem om_sq : om ^ 2 = (starRingEnd ℂ) om := by
  have h := sqrt3_sq
  apply Complex.ext
  · simp only [om, pow_two, Complex.mul_re, Complex.conj_re]
    linarith
  · simp only [om, pow_two, Complex.mul_im, Complex.conj_im]
    ring

theorem normSq_om : Complex.normSq om = 1 := by
  have h := sqrt3_sq
  simp only [om, Complex.normSq_mk]
  linarith

theorem om_cube : om ^ 3 = 1 := by
  have h : om * (starRingEnd ℂ) om = 1 := by rw [Complex.mul_conj, normSq_om, Complex.ofReal_one]
  rw [← om_sq] at h
  linear_combination h

theorem om_sum : 1 + om + om ^ 2 = 0 := by
  rw [om_sq]
  apply Complex.ext
  · simp only [om, Complex.add_re, Complex.conj_re, Complex.one_re, Complex.zero_re]
    norm_num
  · simp only [om, Complex.add_im, Complex.conj_im, Complex.one_im, Complex.zero_im]
    ring

/-! ### The minors of a unitary matrix -/

theorem mul_star_self {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ) : U * star U = 1 :=
  Matrix.mem_unitaryGroup_iff.1 hU

theorem star_mul_self {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ) : star U * U = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 hU

theorem normSq_det {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ) : Complex.normSq U.det = 1 := by
  have h := congrArg Matrix.det (mul_star_self hU)
  rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_one] at h
  have h2 : ((Complex.normSq U.det : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [← Complex.mul_conj, Complex.ofReal_one]
    exact h
  exact Complex.ofReal_injective h2

theorem normSq_adjugate {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ) (i j : Fin 3) :
    Complex.normSq (adjugate U i j) = Complex.normSq (U j i) := by
  have h : adjugate U = U.det • star U := by
    calc adjugate U = adjugate U * (U * star U) := by rw [mul_star_self hU, mul_one]
      _ = U.det • star U := by rw [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
  rw [h, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, normSq_det hU, one_mul, Matrix.star_apply]
  exact Complex.normSq_conj _

theorem p2_comm (U : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) : p2 U i j = p2 U j i := by
  unfold p2
  rw [← Complex.normSq_neg]
  congr 1
  ring

theorem p2_eq {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ) :
    p2 U 0 1 = Complex.normSq (U 2 2) ∧ p2 U 0 2 = Complex.normSq (U 1 2) ∧ p2 U 1 2 = Complex.normSq (U 0 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← normSq_adjugate hU 2 2, Matrix.adjugate_fin_three]
    unfold p2
    congr 1
    simp
    ring
  · rw [← normSq_adjugate hU 2 1, Matrix.adjugate_fin_three, ← Complex.normSq_neg]
    unfold p2
    congr 1
    simp
    ring
  · rw [← normSq_adjugate hU 2 0, Matrix.adjugate_fin_three]
    unfold p2
    congr 1
    simp
    ring

theorem p2_of_ne {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ) (a b c : Fin 3) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : p2 U a b = Complex.normSq (U c 2) := by
  obtain ⟨h01, h02, h12⟩ := p2_eq hU
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hac
    | exact absurd rfl hbc
    | exact h01
    | exact h02
    | exact h12
    | exact (p2_comm U _ _).trans h01
    | exact (p2_comm U _ _).trans h02
    | exact (p2_comm U _ _).trans h12

theorem minor_identity_proof (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (σ : Equiv.Perm (Fin 3)) : p2 U (σ 0) (σ 1) = Complex.normSq (U (σ 2) 2) :=
  p2_of_ne hU _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))

theorem coord_eq {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ) (σ : Equiv.Perm (Fin 3)) :
    coord U σ = Complex.normSq (U (σ 0) 0) * Complex.normSq (U (σ 2) 2) := by
  unfold coord
  rw [minor_identity_proof U hU σ]
  rfl

/-! ### Phases on rows and columns -/

/-- The coordinate at `σ` uses only the rows `σ 0`, `σ 1` and the first two columns, so nothing is asked of `d (σ 2)` and
`e 2`. -/
theorem torus_invariant_used (U : Matrix (Fin 3) (Fin 3) ℂ) (d e : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3))
    (hd0 : ‖d (σ 0)‖ = 1) (hd1 : ‖d (σ 1)‖ = 1) (he0 : ‖e 0‖ = 1) (he1 : ‖e 1‖ = 1) :
    coord (Matrix.of fun i j => d i * U i j * e j) σ = coord U σ := by
  have hD0 : Complex.normSq (d (σ 0)) = 1 := by rw [Complex.normSq_eq_norm_sq, hd0, one_pow]
  have hD1 : Complex.normSq (d (σ 1)) = 1 := by rw [Complex.normSq_eq_norm_sq, hd1, one_pow]
  have hE0 : Complex.normSq (e 0) = 1 := by rw [Complex.normSq_eq_norm_sq, he0, one_pow]
  have hE1 : Complex.normSq (e 1) = 1 := by rw [Complex.normSq_eq_norm_sq, he1, one_pow]
  have hm : ∀ a b : Fin 3, d a * U a 0 * e 0 * (d b * U b 1 * e 1) - d b * U b 0 * e 0 * (d a * U a 1 * e 1) =
      d a * d b * (e 0 * e 1) * (U a 0 * U b 1 - U b 0 * U a 1) := fun a b => by ring
  unfold coord p1 p2
  simp only [Matrix.of_apply]
  rw [hm]
  simp only [Complex.normSq_mul, hD0, hD1, hE0, hE1, one_mul, mul_one]

theorem torus_invariant_proof (U : Matrix (Fin 3) (Fin 3) ℂ) (d e : Fin 3 → ℂ) (hd : ∀ i, ‖d i‖ = 1)
    (he : ∀ j, ‖e j‖ = 1) (σ : Equiv.Perm (Fin 3)) :
    coord (Matrix.of fun i j => d i * U i j * e j) σ = coord U σ :=
  torus_invariant_used U d e σ (hd _) (hd _) (he 0) (he 1)

/-! ### The bound -/

theorem col_sum {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ) (j : Fin 3) :
    Complex.normSq (U 0 j) + Complex.normSq (U 1 j) + Complex.normSq (U 2 j) = 1 := by
  have h := congrFun (congrFun (star_mul_self hU) j) j
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_eq] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_one, ← h, Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  rfl

/-- One index: from `a (1 - c) ≥ 2/9` and `c (1 - a) ≥ 2/9` follows `a (1 - a) ≥ 2/9`, hence `a ≥ 1/3`. -/
theorem third_le {a c : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (h : 2 / 9 ≤ a * (1 - c)) (h' : 2 / 9 ≤ c * (1 - a)) :
    1 / 3 ≤ a := by
  have e1 := mul_le_mul_of_nonneg_right h (sub_nonneg.2 h1)
  have e2 := mul_le_mul_of_nonneg_right h' h0
  have e3 : 2 / 9 ≤ a * (1 - a) := by linarith
  by_contra hlt
  have := mul_pos (sub_pos.2 (not_le.1 hlt)) (show (0 : ℝ) < 2 / 3 - a by linarith [not_le.1 hlt])
  linarith

/-- Two probability vectors with `a i * c j ≥ 1/9` for `i ≠ j` are both constant. -/
theorem flat_real (a c : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i) (sa : a 0 + a 1 + a 2 = 1)
    (sc : c 0 + c 1 + c 2 = 1) (h : ∀ i j, i ≠ j → 1 / 9 ≤ a i * c j) : ∀ i, a i = 1 / 3 ∧ c i = 1 / 3 := by
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h10 := h 1 0 (by decide)
  have h12 := h 1 2 (by decide)
  have h20 := h 2 0 (by decide)
  have h21 := h 2 1 (by decide)
  have a0 := ha 0
  have a1 := ha 1
  have a2 := ha 2
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  have ec0 : 1 - c 0 = c 1 + c 2 := by linarith
  have ec1 : 1 - c 1 = c 0 + c 2 := by linarith
  have ec2 : 1 - c 2 = c 0 + c 1 := by linarith
  have ea0 : 1 - a 0 = a 1 + a 2 := by linarith
  have ea1 : 1 - a 1 = a 0 + a 2 := by linarith
  have ea2 : 1 - a 2 = a 0 + a 1 := by linarith
  have A0 : 2 / 9 ≤ a 0 * (1 - c 0) := by rw [ec0]; linarith
  have A1 : 2 / 9 ≤ a 1 * (1 - c 1) := by rw [ec1]; linarith
  have A2 : 2 / 9 ≤ a 2 * (1 - c 2) := by rw [ec2]; linarith
  have C0 : 2 / 9 ≤ c 0 * (1 - a 0) := by rw [ea0]; linarith
  have C1 : 2 / 9 ≤ c 1 * (1 - a 1) := by rw [ea1]; linarith
  have C2 : 2 / 9 ≤ c 2 * (1 - a 2) := by rw [ea2]; linarith
  have p0 := third_le a0 (by linarith) A0 C0
  have p1 := third_le a1 (by linarith) A1 C1
  have p2 := third_le a2 (by linarith) A2 C2
  have q0 := third_le c0 (by linarith) C0 A0
  have q1 := third_le c1 (by linarith) C1 A1
  have q2 := third_le c2 (by linarith) C2 A2
  intro i
  fin_cases i
  · exact ⟨by change a 0 = _; linarith, by change c 0 = _; linarith⟩
  · exact ⟨by change a 1 = _; linarith, by change c 1 = _; linarith⟩
  · exact ⟨by change a 2 = _; linarith, by change c 2 = _; linarith⟩

theorem exists_perm : ∀ i j : Fin 3, i ≠ j → ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 2 = j := by decide

theorem flat_of_max_proof (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (hmax : ∀ σ : Equiv.Perm (Fin 3), 1 / 9 ≤ coord U σ) :
    ∀ i, Complex.normSq (U i 0) = 1 / 3 ∧ Complex.normSq (U i 2) = 1 / 3 := by
  refine flat_real (fun i => Complex.normSq (U i 0)) (fun i => Complex.normSq (U i 2))
    (fun _ => Complex.normSq_nonneg _) (fun _ => Complex.normSq_nonneg _) (col_sum hU 0) (col_sum hU 2) ?_
  intro i j hij
  obtain ⟨σ, h0, h2⟩ := exists_perm i j hij
  have h := hmax σ
  rw [coord_eq hU, h0, h2] at h
  exact h

theorem exists_le_proof (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ unitaryGroup (Fin 3) ℂ) :
    ∃ σ : Equiv.Perm (Fin 3), coord U σ ≤ 1 / 9 := by
  by_contra hne
  have hlt : ∀ σ, 1 / 9 < coord U σ := fun σ => not_le.1 fun h => hne ⟨σ, h⟩
  have hf := flat_of_max_proof U hU fun σ => (hlt σ).le
  have h := hlt 1
  rw [coord_eq hU, (hf _).1, (hf _).2] at h
  norm_num at h

/-! ### The Fourier matrix -/

/-- The scalar `1 / √3`. -/
noncomputable def s : ℂ := (((Real.sqrt 3)⁻¹ : ℝ) : ℂ)

theorem s_mul : s * s = 1 / 3 := by
  unfold s
  rw [← Complex.ofReal_mul, ← mul_inv, sqrt3_sq]
  norm_num

theorem s_conj : (starRingEnd ℂ) s = s := Complex.conj_ofReal _

theorem normSq_s : Complex.normSq s = 1 / 3 := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj, s_conj, s_mul]
  norm_num

theorem om_sq_conj : (starRingEnd ℂ) (om ^ 2) = om := by rw [om_sq, Complex.conj_conj]

/-- The nine entries of the Fourier matrix. -/
theorem fourier_entries :
    (fourierMat 0 0 = s ∧ fourierMat 0 1 = s ∧ fourierMat 0 2 = s) ∧
      (fourierMat 1 0 = s ∧ fourierMat 1 1 = s * om ∧ fourierMat 1 2 = s * om ^ 2) ∧
      (fourierMat 2 0 = s ∧ fourierMat 2 1 = s * om ^ 2 ∧ fourierMat 2 2 = s * om) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp [fourierMat, s]

theorem fourier_mem_proof : fourierMat ∈ unitaryGroup (Fin 3) ℂ := by
  obtain ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, h20, h21, h22⟩ := fourier_entries
  have hs := s_mul
  have h3 := om_cube
  have h1 := om_sum
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.star_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h00, h01, h02, h10, h11, h12, h20, h21, h22, star_mul',
      RCLike.star_def, s_conj, om_sq_conj, ← om_sq, Matrix.one_apply_eq, ne_eq, Fin.reduceEq, not_false_eq_true,
      Matrix.one_apply_ne]
  · linear_combination 3 * hs
  · linear_combination s * s * h1
  · linear_combination s * s * h1
  · linear_combination s * s * h1
  · linear_combination 3 * hs + 2 * s * s * h3
  · linear_combination s * s * h1 + s * s * om * h3
  · linear_combination s * s * h1
  · linear_combination s * s * h1 + s * s * om * h3
  · linear_combination 3 * hs + 2 * s * s * h3

theorem normSq_fourier (i j : Fin 3) : Complex.normSq (fourierMat i j) = 1 / 3 := by
  obtain ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, h20, h21, h22⟩ := fourier_entries
  have hs := normSq_s
  have h1 : Complex.normSq (s * om) = 1 / 3 := by rw [Complex.normSq_mul, hs, normSq_om, mul_one]
  have h2 : Complex.normSq (s * om ^ 2) = 1 / 3 := by
    rw [Complex.normSq_mul, hs, om_sq, Complex.normSq_conj, normSq_om, mul_one]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h00, h01, h02, h10, h11, h12, h20, h21, h22, hs, h1, h2]

/-- A unitary matrix all of whose entries have squared modulus `1 / 3` has all six coordinates `1 / 9`. -/
theorem coord_of_flat {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (h : ∀ i j, Complex.normSq (U i j) = 1 / 3) (σ : Equiv.Perm (Fin 3)) : coord U σ = 1 / 9 := by
  rw [coord_eq hU, h, h]
  norm_num

theorem fourier_coord_proof (σ : Equiv.Perm (Fin 3)) : coord fourierMat σ = 1 / 9 :=
  coord_of_flat fourier_mem_proof normSq_fourier σ

theorem conj_fourier_proof (σ : Equiv.Perm (Fin 3)) :
    fourierMat.map (starRingEnd ℂ) ∈ unitaryGroup (Fin 3) ℂ ∧ coord (fourierMat.map (starRingEnd ℂ)) σ = 1 / 9 := by
  have hm : fourierMat.map (starRingEnd ℂ) ∈ unitaryGroup (Fin 3) ℂ :=
    Matrix.map_star_mem_unitaryGroup_iff.2 fourier_mem_proof
  refine ⟨hm, coord_of_flat hm (fun i j => ?_) σ⟩
  rw [Matrix.map_apply, Complex.normSq_conj, normSq_fourier]

theorem value_proof :
    IsGreatest {m : ℝ | ∃ U ∈ unitaryGroup (Fin 3) ℂ, ∀ σ : Equiv.Perm (Fin 3), m ≤ coord U σ} (1 / 9) := by
  refine ⟨⟨fourierMat, fourier_mem_proof, fun σ => (fourier_coord_proof σ).ge⟩, ?_⟩
  rintro m ⟨U, hU, hm⟩
  obtain ⟨σ, hσ⟩ := exists_le_proof U hU
  exact (hm σ).trans hσ

/-! ### The phases at a maximizer -/

/-- Three complex numbers of modulus one with sum zero are a rotation of the cube roots of unity. -/
theorem three_phases {x y z : ℂ} (hx : Complex.normSq x = 1) (hy : Complex.normSq y = 1) (hz : Complex.normSq z = 1)
    (h : x + y + z = 0) : (y = x * om ∧ z = x * om ^ 2) ∨ (y = x * om ^ 2 ∧ z = x * om) := by
  have hx' : x * (starRingEnd ℂ) x = 1 := by rw [Complex.mul_conj, hx, Complex.ofReal_one]
  have hy' : y * (starRingEnd ℂ) y = 1 := by rw [Complex.mul_conj, hy, Complex.ofReal_one]
  have hz' : z * (starRingEnd ℂ) z = 1 := by rw [Complex.mul_conj, hz, Complex.ofReal_one]
  have hc : (starRingEnd ℂ) x + (starRingEnd ℂ) y + (starRingEnd ℂ) z = 0 := by
    rw [← map_add, ← map_add, h, map_zero]
  have hq : x * y + y * z + z * x = 0 := by
    linear_combination x * y * z * hc - y * z * hx' - x * z * hy' - x * y * hz'
  have h1 := om_sum
  have h3 := om_cube
  have hp : (y - x * om) * (y - x * om ^ 2) = 0 := by
    linear_combination (x + y) * h - hq - x * y * h1 + x ^ 2 * h3
  rcases mul_eq_zero.1 hp with h' | h'
  · left
    exact ⟨by linear_combination h', by linear_combination h - h' - x * h1⟩
  · right
    exact ⟨by linear_combination h', by linear_combination h - h' - x * h1⟩

theorem phase_sum {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ) :
    phase U 0 + phase U 1 + phase U 2 = 0 := by
  have h := congrFun (congrFun (star_mul_self hU) 0) 2
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_ne (by decide)] at h
  simp only [Matrix.star_apply, RCLike.star_def] at h
  unfold phase
  linear_combination 3 * h

theorem normSq_phase {U : Matrix (Fin 3) (Fin 3) ℂ} {i : Fin 3}
    (h : Complex.normSq (U i 0) = 1 / 3 ∧ Complex.normSq (U i 2) = 1 / 3) : Complex.normSq (phase U i) = 1 := by
  unfold phase
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj, h.1, h.2, Complex.normSq_ofNat]
  norm_num

theorem phases_of_max_proof (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (hmax : ∀ σ : Equiv.Perm (Fin 3), 1 / 9 ≤ coord U σ) :
    ‖phase U 0‖ = 1 ∧
      ((phase U 1 = phase U 0 * om ∧ phase U 2 = phase U 0 * om ^ 2) ∨
        (phase U 1 = phase U 0 * om ^ 2 ∧ phase U 2 = phase U 0 * om)) := by
  have hf := flat_of_max_proof U hU hmax
  refine ⟨?_, three_phases (normSq_phase (hf 0)) (normSq_phase (hf 1)) (normSq_phase (hf 2)) (phase_sum hU)⟩
  have h := normSq_phase (hf 0)
  rw [Complex.normSq_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

end FlagThreeProof
