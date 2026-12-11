import BaseFive.Statement
import Frames36.Basic
import Frames36.FivePoint
import RectangularCB.Complex
import FramesCeiling.Statement
import Mathlib.Tactic.FinCases

/-! The five-point determinant inequality and its Parseval specialization.
Source: the (2,5) base case of Theorem B, DOI 10.5281/zenodo.24987005. -/
namespace BaseFive
open Matrix

noncomputable def D (F : Frame) (i j : Fin 5) : ℝ :=
  Complex.normSq (Frames36.det2 (fun r => F r i) (fun r => F r j))

theorem D_symm (F : Frame) (i j : Fin 5) : D F i j = D F j i := by
  unfold D Frames36.det2
  rw [show F 0 i * F 1 j - F 1 i * F 0 j = -(F 0 j * F 1 i - F 1 j * F 0 i) by ring,
    Complex.normSq_neg]

theorem D_diag (F : Frame) (i : Fin 5) : D F i i = 0 := by simp [D, Frames36.det2, mul_comm]

def pair (i j : Fin 5) (h : i < j) : Fin 2 ↪o Fin 5 :=
  OrderEmbedding.ofStrictMono ![i,j] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all)

theorem minor_pair (F : Frame) (c : Fin 2 ↪o Fin 5) :
    ‖(F.submatrix id c).det‖ ^ 2 = D F (c 0) (c 1) := by
  rw [Complex.sq_norm, Matrix.det_fin_two]
  simp only [D, Frames36.det2, Matrix.submatrix_apply, id_eq, mul_comm]

/-- The ordered determinant sum counts each unordered squared minor twice. -/
theorem ordered_sum (F : Frame) : ∑ i, ∑ j, D F i j =
    2 * ∑ s : RectangularCB.ColSet 2 (Fin 5),
      Complex.normSq (F.submatrix id (RectangularCB.cols s)).det := by
  have h := congrArg Complex.re (RectangularCB.sum_normSq F)
  rw [Complex.ofReal_re] at h
  rw [h, Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_five, D, Frames36.det2,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem homogeneous (F : Frame) (t : ℝ)
    (ht : ∀ c : Fin 2 ↪o Fin 5, t ≤ ‖(F.submatrix id c).det‖ ^ 2) :
    12 * t ≤ ∑ s : RectangularCB.ColSet 2 (Fin 5),
      Complex.normSq (F.submatrix id (RectangularCB.cols s)).det := by
  by_cases hp : 0 < t
  · have hlt (i j : Fin 5) (h : i < j) : t ≤ D F i j := by
      have hh := ht (pair i j h)
      rw [minor_pair] at hh
      exact hh
    have off (i j : Fin 5) (h : i ≠ j) : t ≤ D F i j := by
      rcases lt_or_gt_of_ne h with h | h
      · exact hlt i j h
      · rw [D_symm]; exact hlt j i h
    have h := Frames36.five_point (Matrix.of (D F)) t hp (D_symm F) (D_diag F) off
      (Frames36.rank_lemma (fun i r => F r i))
    change 24*t ≤ ∑ i, ∑ j, D F i j at h
    rw [ordered_sum] at h
    linarith
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt hp)).trans
      (Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))

theorem upper (F : Frame) (hF : F * Fᴴ = 1) (t : ℝ)
    (ht : ∀ c : Fin 2 ↪o Fin 5, t ≤ ‖(F.submatrix id c).det‖ ^ 2) : t ≤ 1/12 := by
  have h := homogeneous F t ht
  rw [RectangularCB.sum_normSq_parseval F hF] at h
  linarith

end BaseFive
