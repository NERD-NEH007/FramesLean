import Five.Moments

namespace Five
open Finset
/-- A sum of five unit vectors reaches squared norm 25 only when they coincide. -/
theorem equal_phases (w : Index → Circle) (h : Complex.normSq (∑ j, (w j : ℂ))=25) :
    ∀ i j, w i=w j := by
  have norm1 (a b) : Complex.normSq ((w a : ℂ)*star (w b : ℂ))=1 := by
    simp [Complex.normSq_mul,Circle.normSq_coe]
  have bd (a b) : ((w a : ℂ)*star (w b : ℂ)).re≤1 := by
    have nn := norm1 a b
    rw [Complex.normSq_apply] at nn
    nlinarith [sq_nonneg (((w a : ℂ)*star (w b : ℂ)).im),sq_nonneg (((w a : ℂ)*star (w b : ℂ)).re-1)]
  have ex := congrArg Complex.re (expansion (fun j => (w j : ℂ)))
  rw [Complex.ofReal_re,h] at ex
  simp only [Complex.re_sum] at ex
  have row (j) : 0≤∑ k, (1-((w j : ℂ)*star (w k : ℂ)).re) :=
    Finset.sum_nonneg fun k _ => sub_nonneg.mpr (bd j k)
  have zero : (∑ j, ∑ k, (1-((w j : ℂ)*star (w k : ℂ)).re))=0 := by
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← ex]
    norm_num
  intro i j
  have r0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => row i)).mp zero i (mem_univ _)
  have t0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (bd i j))).mp r0 j (mem_univ _)
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply Complex.normSq_eq_zero.mp
  rw [Complex.normSq_sub,Circle.normSq_coe,Circle.normSq_coe]
  rw [Complex.star_def] at t0
  linarith

def Dephased (H : HMatrix) := (∀ j,H 0 j=1) ∧ (∀ i,H i 0=1)
theorem fifth_roots (H : HMatrix) (hc : Orthogonal H) (hd : Dephased H) :
    ∀ i j, H i j^5=1 := by
  intro i j
  by_cases hi : i=0
  · simp [hi,hd.1]
  let σ : P := Equiv.swap i 4
  let v : V := ![-5,0,0,0,5] ∘ σ
  have h := equal_phases (word H v) (saturated_moments H hc σ) j 0
  have hv (x : Index) : v x = (if x=0 then -5 else 0) + (if x=i then 5 else 0) := by
    exact (by decide +kernel : ∀ a : Index, a≠0 → ∀ b : Index,
      (![-5,0,0,0,5]:V) (Equiv.swap a 4 b)=(if b=0 then -5 else 0)+(if b=a then 5 else 0)) i hi x
  have word_eq (l : Index) : word H v l=H i l^5 := by
    simp only [word,hv,zpow_add,Finset.prod_mul_distrib]
    simp [apply_ite,hd.1]
  rw [word_eq,word_eq,hd.2,one_pow] at h
  exact h
end Five
