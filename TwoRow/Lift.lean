import TwoRow.Bloch
import Mathlib.Tactic.LinearCombination

/-! Inverse Bloch construction and the Parseval condition. -/
namespace TwoRow
noncomputable section
open Matrix CeilingProof FramesCeiling Finset

theorem column_of_sphere (p : Point) {a : ℝ} (ha : 0 < a) :
    ∃ s t : ℂ, Lifts s t a p := by
  have hz : -1 ≤ p.z := by
    nlinarith [p.unit, sq_nonneg p.x, sq_nonneg p.y, sq_nonneg (p.z + 1)]
  rcases hz.eq_or_lt with h | h
  · have hx : p.x = 0 := by nlinarith [p.unit, sq_nonneg p.y]
    have hy : p.y = 0 := by nlinarith [p.unit, sq_nonneg p.x]
    refine ⟨0, (Real.sqrt a : ℂ), ?_, ?_, ?_, ?_⟩ <;>
      simp [wt, spinX, spinY, spinZ, Complex.normSq_ofReal, Real.mul_self_sqrt ha.le,
        hx, hy, ← h]
  · let r := Real.sqrt (a * (1 + p.z) / 2)
    have hA : 0 < a * (1 + p.z) / 2 :=
      half_pos (mul_pos ha (by linarith))
    have hr : 0 < r := Real.sqrt_pos.2 hA
    have er : r^2 = a * (1 + p.z) / 2 := Real.sq_sqrt hA.le
    let X := a * p.x / (2*r)
    let Y := -(a * p.y) / (2*r)
    have ex : 2*r*X = a*p.x := mul_div_cancel₀ _ (by positivity)
    have ey : 2*r*Y = -(a*p.y) := mul_div_cancel₀ _ (by positivity)
    have ht : X^2 + Y^2 = a * (1 - p.z) / 2 := by
      apply mul_left_cancel₀ (show (2*r)^2 ≠ 0 by positivity)
      calc
        _ = (2*r*X)^2 + (2*r*Y)^2 := by ring
        _ = _ := by
          rw [ex, ey]
          linear_combination a^2 * p.unit - 2*a*(1-p.z) * er
    refine ⟨(r : ℂ), ⟨X,Y⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp only [spinX, spinY, spinZ, wt, Complex.star_def, Complex.ofReal_re,
        Complex.ofReal_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im] <;> linarith only [ht, er, ex, ey]

variable {n : ℕ} {p : Fin n → Point} {w : Fin n → ℝ}

theorem parseval_of_balance {F : Mat 2 n}
    (h : ∀ i, Lifts (F 0 i) (F 1 i) (w i) (p i)) (b : Balanced p w) :
    F * Fᴴ = 1 := by
  have ht := b.total
  have hz := b.z
  simp only [← fun i => (h i).weight, wt, Finset.sum_add_distrib] at ht
  simp only [fun i => (h i).z, spinZ, Finset.sum_sub_distrib] at hz
  have row (k : Fin 2) : ∑ i, Complex.normSq (F k i) = 1 := by
    fin_cases k
    · change ∑ i, Complex.normSq (F 0 i) = 1
      linarith only [ht,hz]
    · change ∑ i, Complex.normSq (F 1 i) = 1
      linarith only [ht,hz]
  have off : ∑ i, F 0 i * star (F 1 i) = 0 := by
    have hx := b.x
    have hy := b.y
    simp only [fun i => (h i).x, spinX, ← Finset.mul_sum, ← Complex.re_sum] at hx
    simp only [fun i => (h i).y, spinY, ← Finset.mul_sum, ← Complex.im_sum] at hy
    apply Complex.ext
    · rw [Complex.zero_re]
      linarith
    · rw [Complex.zero_im]
      linarith
  have rev : ∑ i, F 1 i * star (F 0 i) = 0 := by
    simpa only [star_sum, star_mul, star_star, star_zero] using congrArg star off
  have diag (k : Fin 2) : ∑ i, F k i * star (F k i) = 1 := by
    simp only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum, row, Complex.ofReal_one]
  apply Matrix.ext
  intro i j
  change (∑ k, F i k * star (F j k)) = (if i = j then 1 else 0)
  fin_cases i <;> fin_cases j
  · exact diag 0
  · exact off
  · exact rev
  · exact diag 1

/-- A centered weighted configuration supplies a frame with prescribed column energies. -/
theorem of_points (p : Fin n → Point) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (hb : Balanced p w) (m : ℝ)
    (hf : ∀ i j, i ≠ j → 2*m ≤ w i*w j*(1-dot (p i) (p j))) :
    ∃ F : Mat 2 n, F * Fᴴ = 1 ∧ Floor F m ∧ ∀ i, energy F i = w i := by
  choose s t hs using fun i => column_of_sphere (p i) (hw i)
  let F : Mat 2 n := Matrix.of ![s,t]
  have hl : ∀ i, Lifts (F 0 i) (F 1 i) (w i) (p i) := hs
  refine ⟨F, parseval_of_balance hl hb, (floor_iff_pairs F m).mpr ?_, ?_⟩
  · intro i j hij
    linarith only [(hl i).det (hl j), hf i j hij]
  · intro i
    rw [energy, Fin.sum_univ_two]
    exact (hl i).weight

end
end TwoRow
