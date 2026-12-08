/-
FramesTau.Spectral: the spectral bridge of the proof of the bound on tau (the box lemma on the eigenvalues of A_I).
* `full_sum`: for a Parseval F, sum_j |f_j* psi|^2 = |psi|^2.
* `eig_in`: if lo |v|^2 < v* A v < hi |v|^2 for all v != 0 (A Hermitian 3 x 3), every eigenvalue of A is in (lo, hi).
* `box_gt`: the strict box lemma on (a, 1 - a) with a (1 - a) = 1/12.
* `det_A`, `trace_A`: det A_I = N_I and trace A_I = w_a + w_b + w_c for A_I = F_I F_I*.
* `gt_of_qf`: if tau* |v|^2 < qf_I(v) < (1 - tau*) |v|^2 for all v != 0, then N_I > (1/12)(W_I - 1).
-/
import FramesTau.StatementChecks2
import FramesTau.VertexSum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.LinearCombination

namespace FramesTau

open Matrix Frames36 ComplexConjugate

/-- tau* = 1/2 - 1/sqrt 6. -/
noncomputable def tstar : ℝ := 1 / 2 - 1 / Real.sqrt 6

theorem tstar_eq : tstar = 1 / 2 - 1 / Real.sqrt 6 := rfl

theorem tstar_pos : 0 < tstar := by rw [tstar_eq]; exact tau_star_spec.1

theorem tstar_mul : tstar * (1 - tstar) = 1 / 12 := by rw [tstar_eq]; exact tau_star_spec.2

theorem tstar_lt : 0 < 1 - 2 * tstar := by
  have : 0 < 1 / Real.sqrt 6 := by positivity
  rw [tstar_eq]; linarith

/-- `|ψ|²`. -/
noncomputable def nsq (ψ : Fin 3 → ℂ) : ℝ := ∑ r, Complex.normSq (ψ r)

/-- `ψ* A_I ψ = ∑_{j ∈ I} |f_j* ψ|²` for `I = (a, b, c)` (the body of the pinned statement). -/
noncomputable def qf (F : Matrix (Fin 3) (Fin 6) ℂ) (a b c : Fin 6) (ψ : Fin 3 → ℂ) : ℝ :=
  Complex.normSq (∑ r, star (F r a) * ψ r) + Complex.normSq (∑ r, star (F r b) * ψ r)
    + Complex.normSq (∑ r, star (F r c) * ψ r)

theorem gram_entry (F : Matrix (Fin 3) (Fin 6) ℂ) (hF : F * Fᴴ = 1) (s r : Fin 3) :
    ∑ j, F s j * conj (F r j) = if s = r then 1 else 0 := by
  have h := congrFun (congrFun hF s) r
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.star_def] using h

/-- Parseval: `∑_j |f_j* ψ|² = |ψ|²`. -/
theorem full_sum (F : Matrix (Fin 3) (Fin 6) ℂ) (hF : F * Fᴴ = 1) (ψ : Fin 3 → ℂ) :
    ∑ j, Complex.normSq (∑ r, star (F r j) * ψ r) = nsq ψ := by
  have e00 := gram_entry F hF 0 0
  have e01 := gram_entry F hF 0 1
  have e02 := gram_entry F hF 0 2
  have e10 := gram_entry F hF 1 0
  have e11 := gram_entry F hF 1 1
  have e12 := gram_entry F hF 1 2
  have e20 := gram_entry F hF 2 0
  have e21 := gram_entry F hF 2 1
  have e22 := gram_entry F hF 2 2
  rw [if_pos rfl] at e00 e11 e22
  rw [if_neg (by decide)] at e01 e02 e10 e12 e20 e21
  simp only [Fin.sum_univ_six] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  apply Complex.ofReal_injective
  unfold nsq
  push_cast
  simp only [← Complex.mul_conj, map_sum, map_add, map_mul, Complex.star_def, Complex.conj_conj, Fin.sum_univ_three,
    Fin.sum_univ_six]
  linear_combination (ψ 0 * conj (ψ 0)) * e00 + (ψ 1 * conj (ψ 0)) * e01 + (ψ 2 * conj (ψ 0)) * e02
    + (ψ 0 * conj (ψ 1)) * e10 + (ψ 1 * conj (ψ 1)) * e11 + (ψ 2 * conj (ψ 1)) * e12
    + (ψ 0 * conj (ψ 2)) * e20 + (ψ 1 * conj (ψ 2)) * e21 + (ψ 2 * conj (ψ 2)) * e22

theorem dot_self_re (v : Fin 3 → ℂ) : (star v ⬝ᵥ v).re = nsq v := by
  unfold nsq dotProduct
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

theorem nsq_pos (v : Fin 3 → ℂ) (hv : v ≠ 0) : 0 < nsq v := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hv
  unfold nsq
  calc (0 : ℝ) < Complex.normSq (v r) := Complex.normSq_pos.2 hr
    _ ≤ ∑ s, Complex.normSq (v s) :=
      Finset.single_le_sum (fun s _ => Complex.normSq_nonneg (v s)) (Finset.mem_univ r)

/-- Rayleigh bounds give eigenvalue bounds. -/
theorem eig_in (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsHermitian) (lo hi : ℝ)
    (hlo : ∀ v : Fin 3 → ℂ, v ≠ 0 → lo * nsq v < (star v ⬝ᵥ (A *ᵥ v)).re)
    (hhi : ∀ v : Fin 3 → ℂ, v ≠ 0 → (star v ⬝ᵥ (A *ᵥ v)).re < hi * nsq v) (i : Fin 3) :
    lo < hA.eigenvalues i ∧ hA.eigenvalues i < hi := by
  obtain ⟨v, hv0, hvA⟩ : ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ A *ᵥ v = (hA.eigenvalues i) • v :=
    ⟨_, (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i), hA.mulVec_eigenvectorBasis i⟩
  have hre : (star v ⬝ᵥ (A *ᵥ v)).re = hA.eigenvalues i * nsq v := by
    rw [hvA, dotProduct_smul, Complex.smul_re, dot_self_re, smul_eq_mul]
  have hp := nsq_pos v hv0
  have h1 := hlo v hv0
  have h2 := hhi v hv0
  rw [hre] at h1 h2
  exact ⟨lt_of_mul_lt_mul_right h1 hp.le, lt_of_mul_lt_mul_right h2 hp.le⟩

/-- **Box lemma** (strict form): on the open box `(a, 1 - a)³` with `a (1 - a) = 1/12`, `l0 l1 l2 > (Σ l - 1)/12`. -/
theorem box_gt (a l0 l1 l2 : ℝ) (hab : a * (1 - a) = 1 / 12) (ha : 0 < a) (h2a : 0 < 1 - 2 * a)
    (h0 : a < l0) (h0' : l0 < 1 - a) (h1 : a < l1) (h1' : l1 < 1 - a) (h2 : a < l2) (h2' : l2 < 1 - a) :
    1 / 12 * (l0 + l1 + l2 - 1) < l0 * l1 * l2 := by
  have key : (1 - 2 * a) * (l0 * l1 * l2 - a * (1 - a) * (l0 + l1 + l2 - 1)) =
      a * (1 - a - l0) * (1 - a - l1) * (1 - a - l2) + (1 - a) * (l0 - a) * (l1 - a) * (l2 - a) := by ring
  have p1 : 0 < a * (1 - a - l0) * (1 - a - l1) * (1 - a - l2) :=
    mul_pos (mul_pos (mul_pos ha (by linarith)) (by linarith)) (by linarith)
  have p2 : 0 < (1 - a) * (l0 - a) * (l1 - a) * (l2 - a) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  rw [hab] at key
  have hpos : 0 < l0 * l1 * l2 - 1 / 12 * (l0 + l1 + l2 - 1) := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos h2a.le (not_lt.1 hc)
    linarith
  linarith

theorem det_A (F : Matrix (Fin 3) (Fin 6) ℂ) (a b c : Fin 6) :
    (F.submatrix id ![a, b, c] * (F.submatrix id ![a, b, c])ᴴ).det = ((N F a b c : ℝ) : ℂ) := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose]
  unfold N minor
  simp only [Complex.star_def, Complex.mul_conj]

theorem trace_A (F : Matrix (Fin 3) (Fin 6) ℂ) (a b c : Fin 6) :
    (F.submatrix id ![a, b, c] * (F.submatrix id ![a, b, c])ᴴ).trace = ((w F a + w F b + w F c : ℝ) : ℂ) := by
  push_cast
  rw [w_cast, w_cast, w_cast]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one]
  ring

/-- **Triple bound**: Rayleigh bounds `(τ*, 1 - τ*)` on `A_I` give `N_I > (W_I - 1)/12`. -/
theorem gt_of_qf (F : Matrix (Fin 3) (Fin 6) ℂ) (a b c : Fin 6)
    (hlo : ∀ v : Fin 3 → ℂ, v ≠ 0 → tstar * nsq v < qf F a b c v)
    (hhi : ∀ v : Fin 3 → ℂ, v ≠ 0 → qf F a b c v < (1 - tstar) * nsq v) :
    1 / 12 * (w F a + w F b + w F c - 1) < N F a b c := by
  have hA := Matrix.isHermitian_mul_conjTranspose_self (F.submatrix id ![a, b, c])
  have hq : ∀ v : Fin 3 → ℂ,
      (star v ⬝ᵥ ((F.submatrix id ![a, b, c] * (F.submatrix id ![a, b, c])ᴴ) *ᵥ v)).re = qf F a b c v := by
    intro v
    rw [← qf_eq F a b c v, Complex.ofReal_re]
    rfl
  have he : ∀ i, tstar < hA.eigenvalues i ∧ hA.eigenvalues i < 1 - tstar := fun i =>
    eig_in _ hA tstar (1 - tstar) (fun v hv => by rw [hq]; exact hlo v hv)
      (fun v hv => by rw [hq]; exact hhi v hv) i
  have hdet := hA.det_eq_prod_eigenvalues
  have htr := hA.trace_eq_sum_eigenvalues
  rw [det_A] at hdet
  rw [trace_A] at htr
  simp only [Fin.prod_univ_three, Fin.sum_univ_three] at hdet htr
  have hN : N F a b c = hA.eigenvalues 0 * hA.eigenvalues 1 * hA.eigenvalues 2 := by
    apply Complex.ofReal_injective
    rw [hdet, Complex.ofReal_mul, Complex.ofReal_mul]
    rfl
  have hW : w F a + w F b + w F c = hA.eigenvalues 0 + hA.eigenvalues 1 + hA.eigenvalues 2 := by
    apply Complex.ofReal_injective
    rw [htr, Complex.ofReal_add, Complex.ofReal_add]
    rfl
  rw [hN, hW]
  exact box_gt tstar _ _ _ tstar_mul tstar_pos tstar_lt (he 0).1 (by linarith [(he 0).2]) (he 1).1
    (by linarith [(he 1).2]) (he 2).1 (by linarith [(he 2).2])

end FramesTau
