import ETF6.Opposite
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace Unbiased
open Matrix
abbrev I4 := Fin 4

/-- Dephased order-four Hadamards always have a singular two-by-two submatrix. -/
theorem four_dephased (K : I4 → I4 → ℂ) (hn : ∀ i j, Complex.normSq (K i j)=1)
    (h0 : ∀ i,K 0 i=1) (h1 : ∀ i,K i 0=1) (hr : ∀ i k, i≠k → ∑ j,K i j*star (K k j)=0) :
    ∃ i k a b : I4, i≠k ∧ a≠b ∧ K i a*K k b=K i b*K k a := by
  by_contra! never
  have sum0 (i : I4) (hi : i≠0) : ∑ j,K i j=0 := by simpa [h0] using hr i 0 hi
  have findneg (i : I4) (hi : i≠0) : ∃ a : I4, a≠0 ∧ K i a = -1 := by
    have hs := sum0 i hi
    rw [Fin.sum_univ_four] at hs
    rcases ETF6.opposite_pairs (hn i 0) (hn i 1) (hn i 2) (hn i 3) hs with h|h|h
    · exact ⟨1,by decide,by linear_combination h.1 - (h1 i)⟩
    · exact ⟨2,by decide,by linear_combination h.1 - (h1 i)⟩
    · exact ⟨3,by decide,by linear_combination h.1 - (h1 i)⟩
  obtain ⟨a,ha,ea⟩ := findneg 1 (by decide)
  obtain ⟨b,hb,eb⟩ := findneg 2 (by decide)
  have hab : a≠b := by
    rintro rfl
    exact never 1 2 0 a (by decide) ha.symm (by simp [h1,ea,eb])
  obtain ⟨c,hc⟩ := (by decide +kernel : ∀ a b : I4, a≠0 → b≠0 → a≠b →
    ∃ c : I4, Function.Bijective (![0,a,b,c] : I4 → I4)) a b ha hb hab
  let e := Equiv.ofBijective _ hc
  have sum (v : I4 → ℂ) : v 0+v a+v b+v c=∑ j,v j := by
    have hh := Equiv.sum_comp e v
    conv_lhs at hh => rw [Fin.sum_univ_four]
    exact hh
  have s1 := (sum (K 1)).trans (sum0 1 (by decide))
  have s2 := (sum (K 2)).trans (sum0 2 (by decide))
  rw [h1,ea] at s1
  rw [h1,eb] at s2
  have x : K 1 c= -K 1 b := by linear_combination s1
  have y : K 2 c= -K 2 a := by linear_combination s2
  have orth := (sum (fun j => K 1 j*star (K 2 j))).trans (hr 1 2 (by decide))
  rw [h1,h1,ea,eb,x,y] at orth
  simp only [star_one,star_neg] at orth
  have factor : (1-K 1 b)*(1-star (K 2 a))=0 := by linear_combination orth
  rcases mul_eq_zero.mp factor with u|u
  · exact never 0 1 0 b (by decide) hb.symm (by simp [h0,h1,(sub_eq_zero.mp u).symm])
  · have v : K 2 a=1 := by simpa using congrArg star (sub_eq_zero.mp u).symm
    exact never 0 2 0 a (by decide) ha.symm (by simp [h0,h1,v])

theorem dimension_four (H : I4 → I4 → Circle)
    (hr : ∀ i k, i≠k → ∑ j,(H i j : ℂ)*star (H k j : ℂ)=0) :
    ∃ i k a b : I4, i≠k ∧ a≠b ∧ (H i a : ℂ)*(H k b : ℂ)=(H i b : ℂ)*(H k a : ℂ) := by
  let u := fun i => (H i 0)⁻¹
  let v := fun j => H 0 0/(H 0 j)
  let K := fun i j => u i*H i j*v j
  have h0 (j) : K 0 j=1 := by simp [K,u,v,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  have h1 (i) : K i 0=1 := by simp [K,u,v]
  have hk (i k : I4) (h : i≠k) : ∑ j,(K i j : ℂ)*star (K k j : ℂ)=0 := by
    have entry (j : I4) : (K i j : ℂ)*star (K k j : ℂ) =
        ((u i : ℂ)*star (u k : ℂ))*((H i j : ℂ)*star (H k j : ℂ)) := by
      change ((u i*H i j*v j:Circle):ℂ)*star ((u k*H k j*v j:Circle):ℂ)=_
      simp only [Circle.coe_mul,star_mul]
      have un : (v j : ℂ)*star (v j : ℂ)=1 := by simp [Complex.mul_conj,Circle.normSq_coe]
      linear_combination ((u i:ℂ)*star (u k:ℂ))*((H i j:ℂ)*star (H k j:ℂ))*un
    simp_rw [entry]; rw [← Finset.mul_sum,hr _ _ h,mul_zero]
  obtain ⟨i,k,a,b,hi,ha,eq⟩ := four_dephased (fun i j => (K i j:ℂ)) (fun _ _ => Circle.normSq_coe _)
    (fun j => by simp [h0]) (fun i => by simp [h1]) hk
  refine ⟨i,k,a,b,hi,ha,?_⟩
  change ((u i*H i a*v a : Circle):ℂ)*((u k*H k b*v b : Circle):ℂ)=_ at eq
  simp only [K,Circle.coe_mul] at eq
  apply mul_left_cancel₀ (a:=(u i:ℂ)*(u k:ℂ)*(v a:ℂ)*(v b:ℂ)) (by simp)
  linear_combination eq
end Unbiased
