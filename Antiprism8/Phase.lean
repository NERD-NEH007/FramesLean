import Antiprism8.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The phases of `Antiprism8.frame` are the paper's e^{iφ_k}, φ_k = kπ/4: `phase k = exp(i kπ/4)` for
k = 0, …, 7. With w = e^{iπ/4} = (√2/2)(1 + i) and w² = i, each phase is a power of w. -/
namespace Antiprism8

namespace PhaseProof

theorem hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- e^{iπ/4} = (√2/2)(1 + i). -/
theorem w_eq : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = (⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four]

theorem w2 : (⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) ^ 2 = Complex.I := by
  apply Complex.ext
  · simp [sq, Complex.mul_re]
  · simp [sq, Complex.mul_im]
    linear_combination (1 / 2 : ℝ) * hr

theorem cexp_k (n : ℕ) : Complex.exp ((((n : ℕ) : ℝ) * Real.pi / 4 : ℝ) * Complex.I) =
    Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) ^ n := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem phase_0 : phase 0 = Complex.exp ((((0 : ℕ) : ℝ) * Real.pi / 4 : ℝ) * Complex.I) := by
  rw [cexp_k 0, pow_zero]
  simp [phase]

theorem phase_1 : phase 1 = Complex.exp ((((1 : ℕ) : ℝ) * Real.pi / 4 : ℝ) * Complex.I) := by
  rw [cexp_k 1, w_eq, pow_one]
  simp [phase]

theorem phase_2 : phase 2 = Complex.exp ((((2 : ℕ) : ℝ) * Real.pi / 4 : ℝ) * Complex.I) := by
  rw [cexp_k 2, w_eq, w2]
  simp [phase]

theorem phase_3 : phase 3 = Complex.exp ((((3 : ℕ) : ℝ) * Real.pi / 4 : ℝ) * Complex.I) := by
  rw [cexp_k 3, w_eq, show (⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) ^ 3 = (⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) ^ 2 * (⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) by ring, w2]
  apply Complex.ext <;> simp [phase, Complex.mul_re, Complex.mul_im, pow_succ]

theorem phase_4 : phase 4 = Complex.exp ((((4 : ℕ) : ℝ) * Real.pi / 4 : ℝ) * Complex.I) := by
  rw [cexp_k 4, w_eq, show (⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) ^ 4 = ((⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) ^ 2) ^ 2 by ring, w2]
  apply Complex.ext <;> simp [phase, Complex.mul_re, Complex.mul_im, pow_succ]

theorem phase_5 : phase 5 = Complex.exp ((((5 : ℕ) : ℝ) * Real.pi / 4 : ℝ) * Complex.I) := by
  rw [cexp_k 5, w_eq, show (⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) ^ 5 = ((⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) ^ 2) ^ 2 * (⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) by ring, w2]
  apply Complex.ext <;> simp [phase, Complex.mul_re, Complex.mul_im, pow_succ]

theorem phase_6 : phase 6 = Complex.exp ((((6 : ℕ) : ℝ) * Real.pi / 4 : ℝ) * Complex.I) := by
  rw [cexp_k 6, w_eq, show (⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) ^ 6 = ((⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) ^ 2) ^ 3 by ring, w2]
  apply Complex.ext <;> simp [phase, Complex.mul_re, Complex.mul_im, pow_succ]

theorem phase_7 : phase 7 = Complex.exp ((((7 : ℕ) : ℝ) * Real.pi / 4 : ℝ) * Complex.I) := by
  rw [cexp_k 7, w_eq, show (⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) ^ 7 = ((⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) ^ 2) ^ 3 * (⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) by ring, w2]
  apply Complex.ext <;> simp [phase, Complex.mul_re, Complex.mul_im, pow_succ]

end PhaseProof

/-- `phase k = e^{ikπ/4}` for every k. -/
theorem phase_eq (k : Fin 8) : phase k = Complex.exp ((((k : ℕ) : ℝ) * Real.pi / 4 : ℝ) * Complex.I) := by
  fin_cases k
  exacts [PhaseProof.phase_0, PhaseProof.phase_1, PhaseProof.phase_2, PhaseProof.phase_3, PhaseProof.phase_4,
    PhaseProof.phase_5, PhaseProof.phase_6, PhaseProof.phase_7]

end Antiprism8
