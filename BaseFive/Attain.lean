import BaseFive.Statement
import BaseFive.Upper
import Frames36.Release

/-! Attainment by the indicated two rows and five columns of the six-column Fourier frame. -/
namespace BaseFive
open Matrix Frames36


private theorem zero_col (i : Fin 2) : F0 i.succ 0 = 0 := by
  fin_cases i <;> norm_num [F0]

theorem W_parseval : W * Wᴴ = 1 := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i.succ j.succ)
    Frames36.Release.F0_parseval
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, zero_col,
    zero_mul, zero_add, Matrix.one_apply, Fin.succ_inj] at h
  simpa only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Fin.sum_univ_succ, Matrix.one_apply] using h

theorem triple_factor (i j : Fin 5) :
    N F0 0 i.succ j.succ = (1/2 : ℝ) * D W i j := by
  have h1 : F0 1 0 = 0 := zero_col 0
  have h2 : F0 2 0 = 0 := zero_col 1
  have hs : Complex.normSq (F0 0 0) = 1/2 := by
    change Complex.normSq ((1/Real.sqrt 2 : ℝ) : ℂ) = _
    rw [Complex.normSq_ofReal, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [N, minor_eq_det3, det3, h1, h2, zero_mul, sub_self, mul_zero, sub_zero,
    add_zero, Complex.normSq_mul, hs]
  rfl

theorem W_floor (c : Fin 2 ↪o Fin 5) : (1 : ℝ)/12 ≤ ‖(W.submatrix id c).det‖ ^ 2 := by
  rw [minor_pair]
  have hp : ((0,(c 0).succ,(c 1).succ) : Fin 6 × Fin 6 × Fin 6) ∈ Frames36.triples :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos _, Fin.succ_lt_succ_iff.mpr (c.strictMono (by decide +kernel))⟩
  have h := Frames36.Release.F0_ge _ hp
  change 1/24 ≤ N F0 0 (c 0).succ (c 1).succ at h
  rw [triple_factor] at h
  linarith

end BaseFive
