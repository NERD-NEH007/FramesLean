import Five.Character

namespace FiveCensus
open Matrix Finset
noncomputable def evaluate (a : Coeff) := ∑ t : I,(a t:ℂ)*χ t
theorem det_evaluate (d : ℕ) (r c : Fin d → I) :
    (Matrix.of fun i j => χ (r i*c j)).det=evaluate (terms d r c) := by
  induction d with
  | zero => simp [Matrix.det_isEmpty,evaluate,terms,χ,ite_mul]
  | succ d ih =>
    rw [Matrix.det_succ_row_zero]
    simp only [Matrix.of_apply,evaluate,terms,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,
      Int.cast_one,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hminor : ((Matrix.of fun i j => χ (r i*c j)).submatrix Fin.succ j.succAbove).det =
        evaluate (terms d (r ∘ Fin.succ) (c ∘ j.succAbove)) := ih _ _
    rw [hminor,evaluate,Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (r 0*c j))]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Equiv.coe_addRight,add_sub_cancel_right,char_add];ring

theorem norm_evaluate (a : Coeff) :
    4*Complex.normSq (evaluate a)=(score a).1+(score a).2*Real.sqrt 5 := by
  have ex : (Complex.normSq (evaluate a):ℂ)=∑ i,∑ j,(a i:ℂ)*(a j:ℂ)*χ (i-j) := by
    rw [← Complex.mul_conj,evaluate,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [char_sub,Complex.star_def,map_mul]
    simp;ring
  have he := congrArg Complex.re ex
  simp only [Complex.ofReal_re,Complex.re_sum] at he
  rw [he,score]
  push_cast
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  simp [Complex.mul_re,Complex.mul_im]
  linear_combination (a i:ℝ)*(a j:ℝ)*char_real (i-j)
end FiveCensus
