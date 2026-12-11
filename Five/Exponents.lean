import Five.Roots
import PrimeFourier.Specialize
import Mathlib.Algebra.Polynomial.BigOperators

namespace Five
open Polynomial Finset

theorem vanishing_five {z : ℂ} (hz : IsPrimitiveRoot z 5) (e : Index → Index)
    (he : ∑ i, z^(e i).val=0) : Function.Bijective e := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f : ℤ[X] := ∑ i, X^(e i).val
  have eval1 : f.eval 1=5 := by simp [f,Polynomial.eval_finsetSum]
  have f0 : f≠0 := by intro h; rw [h,eval_zero] at eval1; norm_num at eval1
  have d : f.natDegree≤4 := by
    apply natDegree_sum_le_of_forall_le
    intro i _; rw [natDegree_X_pow]; have := (e i).isLt; omega
  have hdiv : cyclotomic 5 ℤ ∣ f := by
    rw [cyclotomic_eq_minpoly hz (by decide)]
    apply minpoly.isIntegrallyClosed_dvd (hz.isIntegral (by decide))
    simpa [f] using he
  obtain ⟨q,hq⟩ := hdiv
  have q0 : q≠0 := by intro h; simp [h,f0] at hq
  have deg : (cyclotomic 5 ℤ).natDegree=4 := by rw [natDegree_cyclotomic]; decide
  rw [hq,natDegree_mul (cyclotomic_ne_zero 5 ℤ) q0,deg] at d
  have qC := eq_C_of_natDegree_le_zero (p:=q) (by omega)
  rw [hq,qC,eval_mul,eval_C,eval_one_cyclotomic_prime] at eval1
  have qc : q.coeff 0=1 := by omega
  have hf : f=cyclotomic 5 ℤ := by rw [hq,qC,qc,map_one,mul_one]
  apply Finite.surjective_iff_bijective.mp
  intro b
  by_contra! missing
  have hc : f.coeff b.val=0 := by
    simp only [f,finsetSum_coeff,coeff_X_pow]
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with h
    · exact (missing i (Fin.ext (by omega))).elim
    · rfl
  rw [hf,cyclotomic_prime] at hc
  fin_cases b <;> norm_num [Finset.sum_range_succ,coeff_X_pow,coeff_one,coeff_X] at hc

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem orthomorphisms : ∀ f : Index → Index, f 0=0 → Function.Injective f →
    Function.Injective (fun x => f x-x) → ∀ x, f x=f 1*x := by decide +kernel
end Five
