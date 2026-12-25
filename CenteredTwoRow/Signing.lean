import CenteredTwoRow.Statement
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination

/-!
Signings of the equally spaced columns, in complex form `∑ ε k z ^ k` with `z = e^{iπ/n}`.
-/
namespace CenteredTwoRow.Pf
open Real

variable {n : ℕ}

/-- `e^{iπ/n}`. -/
noncomputable def zeta (n : ℕ) : ℂ := Complex.exp (((π / n : ℝ) : ℂ) * Complex.I)

theorem zeta_pow (n k : ℕ) : zeta n ^ k = Complex.exp (((π * (k : ℕ) / n : ℝ) : ℂ) * Complex.I) := by
  rw [zeta, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem zeta_prim (hn : n ≠ 0) : IsPrimitiveRoot (zeta n) (2 * n) := by
  have h := Complex.isPrimitiveRoot_exp (2 * n) (by omega)
  have e : zeta n = Complex.exp (2 * π * Complex.I / ((2 * n : ℕ) : ℂ)) := by
    rw [zeta]; congr 1
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    push_cast; field_simp
  rwa [e]

theorem zeta_pow_self (hn : n ≠ 0) : zeta n ^ n = -1 := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [zeta_pow, mul_div_assoc, div_self this, mul_one, Complex.exp_pi_mul_I]

/-- The complex form of `SignedSumZero`. -/
theorem signedSum_iff (ε : Fin n → ℝ) : SignedSumZero n ε ↔ ∑ k : Fin n, (ε k : ℂ) * zeta n ^ (k : ℕ) = 0 := by
  rw [Complex.ext_iff, Complex.re_sum, Complex.im_sum]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, zeta_pow, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.zero_re, Complex.zero_im]
  exact Iff.rfl

/-- Blocks of length `m` with alternating signs. -/
theorem block_sum (z : ℂ) {m : ℕ} (hm : 0 < m) (q : ℕ) :
    ∑ k ∈ Finset.range (m * q), (-1 : ℂ) ^ (k / m) * z ^ k =
      (∑ r ∈ Finset.range m, z ^ r) * ∑ j ∈ Finset.range q, (-z ^ m) ^ j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Nat.mul_add_div hm, Nat.div_eq_of_lt (Finset.mem_range.1 hr), add_zero, pow_add, pow_mul, neg_pow (z ^ m)]
    ring

/-- An odd divisor other than `1` gives a signing with sum zero. -/
theorem signing_of_odd_dvd {p : ℕ} (hp : Odd p) (hp1 : p ≠ 1) (hpn : p ∣ n) :
    ∃ ε : Fin n → ℝ, IsSigning ε ∧ SignedSumZero n ε := by
  obtain ⟨m, rfl⟩ := hpn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp [SignedSumZero]⟩
  have hp0 : 0 < p := hp.pos
  have hn : p * m ≠ 0 := (Nat.mul_pos hp0 hm).ne'
  refine ⟨fun k => (-1) ^ ((k : ℕ) / m), fun k => neg_one_pow_eq_or ℝ _, ?_⟩
  rw [signedSum_iff]
  set z := zeta (p * m) with hz
  have h1 : ∑ k : Fin (p * m), (((-1 : ℝ) ^ ((k : ℕ) / m) : ℝ) : ℂ) * z ^ (k : ℕ) =
      ∑ k ∈ Finset.range (m * p), (-1 : ℂ) ^ (k / m) * z ^ k := by
    rw [mul_comm m p, ← Fin.sum_univ_eq_sum_range (fun k => (-1 : ℂ) ^ (k / m) * z ^ k)]
    exact Finset.sum_congr rfl fun k _ => by push_cast; rfl
  have hw : (-z ^ m) ^ p = 1 := by
    rw [neg_pow, hp.neg_one_pow, ← pow_mul, mul_comm m p, hz, zeta_pow_self hn]; norm_num
  have hw1 : -z ^ m ≠ 1 := by
    intro h
    have h2 : z ^ (2 * m) = 1 := by
      rw [mul_comm, pow_mul]
      have : z ^ m = -1 := by linear_combination -h
      rw [this]; norm_num
    have h3 := Nat.le_of_dvd (by omega) ((zeta_prim hn).dvd_of_pow_eq_one _ h2)
    have h4 : 2 ≤ p := by omega
    have := Nat.mul_le_mul_right m h4
    omega
  rw [h1, block_sum z hm, geom_sum_eq hw1, hw, sub_self, zero_div, mul_zero]

/-- For a power of two the powers `z ^ k`, `k < n`, are linearly independent over `ℚ`. -/
theorem no_signing {a : ℕ} (hn : n = 2 ^ a) (ε : Fin n → ℝ) (hε : IsSigning ε) : ¬ SignedSumZero n ε := by
  rw [signedSum_iff]
  intro h
  have hn0 : 0 < n := by rw [hn]; positivity
  let q : Fin n → ℚ := fun k => if ε k = 1 then 1 else -1
  have hq : ∀ k, ((q k : ℚ) : ℂ) = (ε k : ℂ) := fun k => by
    rcases hε k with h | h
    · simp [q, h]
    · have : ¬ (-1 : ℝ) = 1 := by norm_num
      simp [q, h, this]
  let P : Polynomial ℚ := ∑ k : Fin n, Polynomial.C (q k) * Polynomial.X ^ (k : ℕ)
  have hroot : Polynomial.aeval (zeta n) P = 0 := by
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, eq_ratCast, hq]
    exact h
  have hdeg : P.degree < n := Polynomial.degree_sum_fin_lt q
  have hmin : (minpoly ℚ (zeta n)).natDegree = n := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat (zeta_prim hn0.ne') (by omega), Polynomial.natDegree_cyclotomic, hn,
      ← pow_succ', Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos a)]
    simp
  have hint : minpoly ℚ (zeta n) ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hmin; omega
  have hP : P = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt (minpoly.dvd ℚ _ hroot)
    (by rw [Polynomial.degree_eq_natDegree hint, hmin]; exact hdeg)
  have hc : P.coeff 0 = q ⟨0, hn0⟩ := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single ⟨0, hn0⟩]
    · simp
    · intro k _ hk
      have : (0 : ℕ) ≠ k := fun h => hk (Fin.ext h.symm)
      simp [this]
    · simp
  rw [hP, Polynomial.coeff_zero] at hc
  have : q ⟨0, hn0⟩ ≠ 0 := by simp only [q]; split_ifs <;> norm_num
  exact this hc.symm

end CenteredTwoRow.Pf
