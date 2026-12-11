import Five.Dual
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Five
open Finset
def inc (v : V) (i : Fin 5) : V := fun j => v j + if j=i then 1 else 0
abbrev P := Equiv.Perm (Fin 5)
noncomputable def average (f : V → ℝ) (v : V) := (∑ σ : P, f (v ∘ σ))/120

theorem saturation (f : V → ℝ) (hz : f 0=25) (hn : ∀ v,f (-v)=f v)
    (hl : ∀ v, 0≤f v) (hu : ∀ v, f v≤25) (hr : ∀ v, ∑ i, f (inc v i)=25) :
    ∀ σ : P, f (![-5,0,0,0,5] ∘ σ)=25 := by
  classical
  have card : Fintype.card P=120 := by rw [Fintype.card_perm,Fintype.card_fin]; decide
  have const : (∑ _ : P, (25:ℝ))=120*25 := by simp [card]
  have le (v : V) : ∑ σ : P, f (v ∘ σ)≤120*25 := const ▸ Finset.sum_le_sum fun _ _ => hu _
  have hp (v : V) (τ : P) : average f (v ∘ τ)=average f v := by
    unfold average; congr 1
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : P => f (v ∘ σ))
  have hr' (v : V) : ∑ i, average f (inc v i)=25 := by
    simp only [average,← Finset.sum_div]
    rw [Finset.sum_comm]
    have one (σ : P) : (∑ i, f ((inc v i) ∘ σ))=25 := by
      rw [← Equiv.sum_comp σ]
      convert hr (v ∘ σ) using 2 with i
      congr 1
      funext j
      simp [inc,σ.injective.eq_iff]
    simp [one,card]
  have at0 : average f ![0,0,0,0,0]=25 := by
    have eq (σ : P) : (![0,0,0,0,0]:V) ∘ σ=0 := by funext j; change (![0,0,0,0,0]:V) (σ j)=0; generalize σ j=i; fin_cases i <;> rfl
    simp [average,eq,hz,card]
  have hd := moment_dual (average f) hp (by
    intro v; unfold average; congr 1; apply Finset.sum_congr rfl
    intro σ _; exact hn (v ∘ σ)) (by
    intro a b c d e
    have h := hr' ![a,b,c,d,e]
    rw [Fin.sum_univ_five] at h
    have e0 : inc ![a,b,c,d,e] 0=![a+1,b,c,d,e] := by funext j; fin_cases j <;> simp [inc]
    have e1 : inc ![a,b,c,d,e] 1=![a,b+1,c,d,e] := by funext j; fin_cases j <;> simp [inc]
    have e2 : inc ![a,b,c,d,e] 2=![a,b,c+1,d,e] := by funext j; fin_cases j <;> simp [inc]
    have e3 : inc ![a,b,c,d,e] 3=![a,b,c,d+1,e] := by funext j; fin_cases j <;> simp [inc]
    have e4 : inc ![a,b,c,d,e] 4=![a,b,c,d,e+1] := by funext j; fin_cases j <;> simp [inc]
    simpa only [e0,e1,e2,e3,e4] using h
    ) at0 (fun v => div_nonneg (Finset.sum_nonneg fun _ _ => hl _) (by norm_num))
      (fun v => (div_le_iff₀ (by norm_num : (0:ℝ)<120)).mpr (by linarith [le v]))
  have eqsum : (∑ σ : P, (25-f (![-5,0,0,0,5] ∘ σ)))=0 := by
    rw [Finset.sum_sub_distrib,const]; unfold average at hd; linarith
  intro σ
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => sub_nonneg.mpr (hu _))).mp eqsum σ (mem_univ _)
  linarith
end Five
