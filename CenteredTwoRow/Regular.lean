import CenteredTwoRow.TwoRows
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
The equally spaced frame: it is Parseval for `n ≥ 2`, its least squared minor is `ν n`, and column signs change neither.
-/
namespace CenteredTwoRow.Pf
open Matrix Real

variable {n : ℕ}

theorem minor_two (F : Matrix (Fin 2) (Fin n) ℝ) (c : Fin 2 ↪o Fin n) :
    minor F c = (F 0 (c 0) * F 1 (c 1) - F 0 (c 1) * F 1 (c 0)) ^ 2 := by
  rw [minor, Real.norm_eq_abs, sq_abs, Matrix.det_fin_two]
  rfl

/-- `F` is Parseval when its rows are orthonormal. -/
theorem parseval_iff (F : Matrix (Fin 2) (Fin n) ℝ) : F ∈ parseval ℝ 2 n ↔
    ∑ k, F 0 k * F 0 k = 1 ∧ ∑ k, F 0 k * F 1 k = 0 ∧ ∑ k, F 1 k * F 1 k = 1 := by
  constructor
  · intro hF
    have hF' : F * Fᴴ = 1 := hF
    refine ⟨?_, ?_, ?_⟩
    · simpa [Matrix.mul_apply] using congrFun (congrFun hF' 0) 0
    · simpa [Matrix.mul_apply] using congrFun (congrFun hF' 0) 1
    · simpa [Matrix.mul_apply] using congrFun (congrFun hF' 1) 1
  · rintro ⟨h0, h1, h2⟩
    have h1' : ∑ k, F 1 k * F 0 k = 0 := by rw [← h1]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    change F * Fᴴ = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h0, h1, h1', h2]

/-- The double angles sum to zero. -/
theorem sum_double (hn : 2 ≤ n) :
    ∑ k : Fin n, cos (2 * (π * (k : ℕ) / n)) = 0 ∧ ∑ k : Fin n, sin (2 * (π * (k : ℕ) / n)) = 0 := by
  have h := (Complex.isPrimitiveRoot_exp n (by omega)).geom_sum_eq_zero (by omega)
  rw [← Fin.sum_univ_eq_sum_range (fun k => Complex.exp (2 * π * Complex.I / n) ^ k)] at h
  have e : ∀ k : Fin n, Complex.exp (2 * π * Complex.I / n) ^ (k : ℕ) =
      Complex.exp (((2 * (π * (k : ℕ) / n) : ℝ) : ℂ) * Complex.I) := fun k => by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp only [e] at h
  constructor
  · have := congrArg Complex.re h
    simpa only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] using this
  · have := congrArg Complex.im h
    simpa only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.zero_im] using this

theorem regFrame_zero (k : Fin n) : regFrame n 0 k = √(2 / n) * cos (π * (k : ℕ) / n) := rfl

theorem regFrame_one (k : Fin n) : regFrame n 1 k = √(2 / n) * sin (π * (k : ℕ) / n) := rfl

theorem regFrame_parseval (hn : 2 ≤ n) : regFrame n ∈ parseval ℝ 2 n := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : √(2 / (n : ℝ)) * √(2 / (n : ℝ)) = 2 / n := Real.mul_self_sqrt (by positivity)
  obtain ⟨hc, hd⟩ := sum_double hn
  have hone : ∑ _k : Fin n, (1 / n : ℝ) = 1 := by simp [h0.ne']
  rw [parseval_iff]
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ k : Fin n, regFrame n 0 k * regFrame n 0 k = 1 / n + 1 / n * cos (2 * (π * (k : ℕ) / n)) := fun k => by
      rw [regFrame_zero, cos_two_mul]
      linear_combination cos (π * (k : ℕ) / n) ^ 2 * hs
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hc, hone, mul_zero, add_zero]
  · have : ∀ k : Fin n, regFrame n 0 k * regFrame n 1 k = 1 / n * sin (2 * (π * (k : ℕ) / n)) := fun k => by
      rw [regFrame_zero, regFrame_one, sin_two_mul]
      linear_combination cos (π * (k : ℕ) / n) * sin (π * (k : ℕ) / n) * hs
    simp only [this, ← Finset.mul_sum, hd, mul_zero]
  · have : ∀ k : Fin n, regFrame n 1 k * regFrame n 1 k = 1 / n - 1 / n * cos (2 * (π * (k : ℕ) / n)) := fun k => by
      rw [regFrame_one, cos_two_mul]
      linear_combination sin (π * (k : ℕ) / n) ^ 2 * hs + 2 / n * sin_sq_add_cos_sq (π * (k : ℕ) / n)
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hc, hone, mul_zero, sub_zero]

theorem regFrame_minor (hn : 2 ≤ n) (c : Fin 2 ↪o Fin n) :
    minor (regFrame n) c = 4 / (n : ℝ) ^ 2 * sin (π * (((c 1 : ℕ) : ℝ) - ((c 0 : ℕ) : ℝ)) / n) ^ 2 := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : √(2 / (n : ℝ)) ^ 2 = 2 / n := Real.sq_sqrt (by positivity)
  have e : regFrame n 0 (c 0) * regFrame n 1 (c 1) - regFrame n 0 (c 1) * regFrame n 1 (c 0) =
      2 / n * sin (π * (((c 1 : ℕ) : ℝ) - ((c 0 : ℕ) : ℝ)) / n) := by
    rw [mul_sub, sub_div, sin_sub, regFrame_zero, regFrame_zero, regFrame_one, regFrame_one]
    linear_combination (cos (π * ((c 0 : Fin n) : ℕ) / n) * sin (π * ((c 1 : Fin n) : ℕ) / n) -
      cos (π * ((c 1 : Fin n) : ℕ) / n) * sin (π * ((c 0 : Fin n) : ℕ) / n)) * hs
  rw [minor_two, e]; ring

theorem emb_lt (c : Fin 2 ↪o Fin n) : c 0 < c 1 := c.strictMono (by decide)

theorem nu_le_regFrame_minor (hn : 2 ≤ n) (c : Fin 2 ↪o Fin n) : nu n ≤ minor (regFrame n) c := by
  have hlt : (c 0 : ℕ) < (c 1 : ℕ) := emb_lt c
  have h1 : ((c 0 : ℕ) : ℝ) + 1 ≤ ((c 1 : ℕ) : ℝ) := by exact_mod_cast hlt
  have h2 : ((c 1 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (c 1).2
  have h3 : (0 : ℝ) ≤ ((c 0 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [regFrame_minor hn, nu]
  have := sin_ge (n := n) (d := ((c 1 : ℕ) : ℝ) - ((c 0 : ℕ) : ℝ)) (by linarith) (by linarith)
  have hp := sin_step_pos hn
  gcongr

theorem regFrame_least (hn : 2 ≤ n) : least (regFrame n) = nu n := by
  obtain ⟨c, h0, h1⟩ := exists_pair (i := (⟨0, by omega⟩ : Fin n)) (j := ⟨1, by omega⟩) (Fin.lt_def.2 (by simp))
  have : Nonempty (Fin 2 ↪o Fin n) := ⟨c⟩
  refine le_antisymm (upper_bound _ (regFrame_parseval hn)) (le_ciInf (nu_le_regFrame_minor hn))

/-! ### Column signs -/

theorem sign_sq {ε : Fin n → ℝ} (hε : IsSigning ε) (k : Fin n) : ε k * ε k = 1 := by
  rcases hε k with h | h <;> rw [h] <;> norm_num

/-- The frame `F` with column `k` multiplied by `ε k`. -/
def signed (ε : Fin n → ℝ) (F : Matrix (Fin 2) (Fin n) ℝ) : Matrix (Fin 2) (Fin n) ℝ :=
  Matrix.of fun i k => ε k * F i k

theorem signed_apply (ε : Fin n → ℝ) (F : Matrix (Fin 2) (Fin n) ℝ) (i : Fin 2) (k : Fin n) :
    signed ε F i k = ε k * F i k := rfl

theorem signed_parseval {ε : Fin n → ℝ} (hε : IsSigning ε) {F : Matrix (Fin 2) (Fin n) ℝ}
    (hF : F ∈ parseval ℝ 2 n) : signed ε F ∈ parseval ℝ 2 n := by
  have e : ∀ i j k, signed ε F i k * signed ε F j k = F i k * F j k := fun i j k => by
    rw [signed_apply, signed_apply]
    linear_combination F i k * F j k * sign_sq hε k
  rw [parseval_iff] at hF ⊢
  simpa only [e] using hF

theorem signed_least {ε : Fin n → ℝ} (hε : IsSigning ε) (F : Matrix (Fin 2) (Fin n) ℝ) :
    least (signed ε F) = least F := by
  refine iInf_congr fun c => ?_
  rw [minor_two, minor_two]
  simp only [signed_apply]
  have h0 := sign_sq hε (c 0)
  have h1 := sign_sq hε (c 1)
  linear_combination (F 0 (c 0) * F 1 (c 1) - F 0 (c 1) * F 1 (c 0)) ^ 2 * (ε (c 1) * ε (c 1) * h0 + h1)

end CenteredTwoRow.Pf
