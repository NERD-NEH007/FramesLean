import ETF6.Index
import ETF6.Compiled
import ETF6.Opposite
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Notation

namespace ETF6
open Matrix
abbrev PhaseMap := V →+ Additive Circle
noncomputable def value (f : PhaseMap) (x : V) : Circle := (f x).toMul

noncomputable def seidel (f : PhaseMap) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j => if i=j then 0 else (value f (edgeForm i j) : ℂ)

private theorem add_value (f : PhaseMap) (x y : V) :
    value f (x+y)=value f x*value f y := congrArg Additive.toMul (map_add f x y)

private theorem term_sum (f : PhaseMap) (h : seidel f * seidel f = (5:ℂ) • 1) (r : Fin 15) :
    ∑ n, (value f (term r n):ℂ)=0 := by
  let i := (rowPair r).1
  let j := (rowPair r).2
  have hij := ordered_pair r
  have hh := congrFun (congrFun h i) j
  rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,if_neg hij,smul_zero] at hh
  let e := Equiv.ofBijective _ (reindex_six r)
  have hs := Equiv.sum_comp e (fun k => seidel f i k * seidel f k j)
  rw [← hs] at hh
  simp only [Fin.sum_univ_six] at hh
  change seidel f i i * seidel f i j + seidel f i j * seidel f j j +
    seidel f i (other r 0)*seidel f (other r 0) j + seidel f i (other r 1)*seidel f (other r 1) j +
    seidel f i (other r 2)*seidel f (other r 2) j + seidel f i (other r 3)*seidel f (other r 3) j=0 at hh
  have hd (k) : seidel f k k=0 := by simp [seidel]
  have hv (n) : seidel f i (other r n)*seidel f (other r n) j=(value f (term r n):ℂ) := by
    simp only [seidel, Matrix.of_apply,if_neg (other_indices r n).1,if_neg (other_indices r n).2,
      term,add_value,Circle.coe_mul,i,j]
  simpa only [hd,zero_mul,mul_zero,zero_add,hv,Fin.sum_univ_four] using hh

theorem negative_triangle (f : PhaseMap) (hs : value f (basis 0) = -1)
    (hc : seidel f * seidel f = (5:ℂ) • 1) :
    ∃ i j k : Fin 6, i<j ∧ j<k ∧ seidel f i j * seidel f j k * seidel f k i = -1 := by
  have zero_iff (v : V) : f v=0 ↔ (value f v : ℂ)=1 := by
    rw [Circle.coe_eq_one]
    exact Iff.rfl
  have neg : (value f (basis 0):ℂ) = -1 := by simp [hs]
  have sgn : f (basis 0) ≠ 0 := by intro h; have := (zero_iff _).mp h; rw [neg] at this; norm_num at this
  have tors (i) (hi : f (basis i+basis i)=0) : f (basis i)=0 ∨ f (basis i+basis 0)=0 := by
    have eq := (zero_iff _).mp hi
    rw [add_value,Circle.coe_mul] at eq
    have cases := mul_eq_zero.mp (show ((value f (basis i):ℂ)-1)*((value f (basis i):ℂ)+1)=0 by linear_combination eq)
    rcases cases with h|h
    · exact Or.inl ((zero_iff _).mpr (sub_eq_zero.mp h))
    · apply Or.inr; apply (zero_iff _).mpr; rw [add_value,Circle.coe_mul,neg]; linear_combination -h
  have rows (r) : ∃ k : Fin 3, ∀ j, f (pairings r k j)=0 := by
    let u (n : Fin 4) : ℂ := value f (term r n)
    have hu (n) : Complex.normSq (u n)=1 := Circle.normSq_coe _
    have eq : u 0+u 1+u 2+u 3=0 := by simpa only [Fin.sum_univ_four,u] using term_sum f hc r
    have solve (k j) (he : u (positions k j).1 + u (positions k j).2=0) : f (pairings r k j)=0 := by
      rw [forms_correct,map_sub,sub_eq_zero]
      apply Additive.toMul.injective
      apply Subtype.ext
      change (value f (basis 0+term r (positions k j).1) : ℂ)=u (positions k j).2
      rw [add_value,Circle.coe_mul,neg]
      change (-1:ℂ)*u _=u _
      linear_combination -he
    rcases opposite_pairs (hu 0) (hu 1) (hu 2) (hu 3) eq with h|h|h
    · refine ⟨0,fun j => solve _ _ ?_⟩; fin_cases j; exacts [h.1,h.2]
    · refine ⟨1,fun j => solve _ _ ?_⟩; fin_cases j; exacts [h.1,h.2]
    · refine ⟨2,fun j => solve _ _ ?_⟩; fin_cases j; exacts [h.1,h.2]
  have start : f (basis 0+basis 0)=0 := by
    apply (zero_iff _).mpr
    rw [add_value,Circle.coe_mul,neg]; norm_num
  obtain ⟨t,ht⟩ := check_sound f pairings triangleTargets fullTree sgn tors rows
    [basis 0+basis 0] (by simpa using start) complete_tree
  obtain ⟨h1,h2⟩ := distinct_vertices t
  refine ⟨_,_,_,h1,h2,?_⟩
  have hh := (zero_iff _).mp ht
  rw [targets_correct] at hh
  simp only [add_value,Circle.coe_mul,neg] at hh
  simp only [seidel, Matrix.of_apply,if_neg h1.ne,if_neg h2.ne,if_neg (h1.trans h2).ne']
  linear_combination -hh
end ETF6
