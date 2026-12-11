import Five.Average
import Mathlib.Analysis.Complex.Circle

namespace Five
open Finset
abbrev Index := Fin 5
abbrev HMatrix := Index → Index → Circle
def Orthogonal (H : HMatrix) : Prop := ∀ j k, ∑ i, (H i j : ℂ)*star (H i k : ℂ) =
  if j=k then 5 else 0
noncomputable def word (H : HMatrix) (v : V) (j : Index) := ∏ i, H i j^v i
noncomputable def moment (H : HMatrix) (v : V) := Complex.normSq (∑ j, (word H v j : ℂ))
private theorem step_word (H : HMatrix) (v : V) (i j : Index) :
    word H (inc v i) j=word H v j * H i j := by
  simp only [word,inc,zpow_add,Finset.prod_mul_distrib]
  congr 1
  simp [apply_ite]
theorem expansion (w : Index → ℂ) :
    (Complex.normSq (∑ j, w j) : ℂ)= ∑ j, ∑ k, w j*star (w k) := by
  rw [← Complex.mul_conj]; simp only [Complex.star_def,map_sum,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem recurrence (H : HMatrix) (hc : Orthogonal H) (v : V) :
    ∑ i,moment H (inc v i)=25 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [moment,expansion,step_word,Circle.coe_mul,star_mul]
  let w := fun j => (word H v j : ℂ)
  calc ∑ i : Index, ∑ j : Index, ∑ k : Index, w j*(H i j : ℂ)*(star (H i k : ℂ)*star (w k)) =
      ∑ j : Index, ∑ k : Index, ∑ i : Index, (w j*star (w k))*((H i j : ℂ)*star (H i k : ℂ)) := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro i _; ring
    _ = 25 := by
      have inner (j k : Index) : (∑ i : Index, (w j*star (w k))*((H i j : ℂ)*star (H i k : ℂ)))=
          (w j*star (w k))*(if j=k then 5 else 0) := by rw [← Finset.mul_sum,hc j k]
      simp only [inner,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      simp [w,Complex.mul_conj,Circle.normSq_coe]
      norm_num

theorem saturated_moments (H : HMatrix) (hc : Orthogonal H) :
    ∀ σ : P, moment H (![-5,0,0,0,5] ∘ σ)=25 := by
  apply saturation (moment H)
  · norm_num [moment,word,Pi.zero_apply,Complex.normSq_natCast]
  · intro v
    have hw (j) : word H (-v) j=(word H v j)⁻¹ := by simp [word,Pi.neg_apply,zpow_neg,Finset.prod_inv_distrib]
    simp only [moment,hw,Circle.coe_inv_eq_conj,← map_sum,Complex.normSq_conj]
  · exact fun _ => Complex.normSq_nonneg _
  · intro v
    have bound := norm_sum_le (s:=Finset.univ) (fun j : Index => (word H v j : ℂ))
    simp [Circle.norm_coe] at bound
    rw [moment,Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (∑ j, (word H v j : ℂ)),sq_nonneg (5-‖∑ j, (word H v j : ℂ)‖)]
  · exact recurrence H hc
end Five
