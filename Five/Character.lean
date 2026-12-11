import Five.Model
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FiveCensus
open Matrix Finset
noncomputable def zeta : ℂ := Complex.exp (2*Real.pi*Complex.I/5)
theorem primitive : IsPrimitiveRoot zeta 5 := Complex.isPrimitiveRoot_exp 5 (by decide)
noncomputable def χ (x : I) : ℂ := zeta^x.val
theorem char_add (x y : I) : χ (x+y)=χ x*χ y := by
  rw [χ,χ,χ,← pow_add,Fin.val_add]
  simpa only [← primitive.eq_orderOf] using pow_mod_orderOf zeta (x.val+y.val)
theorem char_unit (x : I) : χ x*star (χ x)=1 := by
  rw [Complex.star_def,Complex.mul_conj]
  have h : Complex.normSq zeta=1 := by
    rw [Complex.normSq_eq_norm_sq,Complex.norm_eq_one_of_pow_eq_one primitive.pow_eq_one (by decide)];norm_num
  simp [χ,h]
theorem char_sub (x y : I) : χ (x-y)=χ x*star (χ y) := by
  have h := char_add (x-y) y
  rw [sub_add_cancel] at h
  rw [h,mul_assoc,char_unit,mul_one]

theorem char_real (x : I) : 4*(χ x).re=(real4 x).1+(real4 x).2*Real.sqrt 5 := by
  have re (a : I) : (χ a).re=Real.cos (2*Real.pi*(a.val/5)) := by
    change (Complex.exp (2*Real.pi*Complex.I/5)^a.val).re=_
    rw [← Complex.exp_nat_mul,← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    ring
  have symm (a : I) : (χ (-a)).re=(χ a).re := by
    have h := char_sub 0 a
    rw [zero_sub,show χ 0=1 from pow_zero _,one_mul] at h
    rw [h,Complex.star_def,Complex.conj_re]
  have h1 : 4*(χ 1).re = -1+Real.sqrt 5 := by
    rw [re,show 2*Real.pi*((((1:I).val:ℕ):ℝ)/5)=2*(Real.pi/5) by norm_num;ring,
      Real.cos_two_mul,Real.cos_pi_div_five]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  have h2 : 4*(χ 2).re= -1-Real.sqrt 5 := by
    rw [re,show 2*Real.pi*((((2:I).val:ℕ):ℝ)/5)=Real.pi-Real.pi/5 by norm_num;ring,
      Real.cos_pi_sub,Real.cos_pi_div_five];ring
  fin_cases x
  · change 4*(zeta^0).re=(4:ℤ)+(0:ℤ)*Real.sqrt 5
    norm_num
  · change 4*(χ 1).re=(-1:ℤ)+(1:ℤ)*Real.sqrt 5
    simpa using h1
  · change 4*(χ 2).re=(-1:ℤ)+(-1:ℤ)*Real.sqrt 5
    simpa [sub_eq_add_neg] using h2
  · change 4*(χ (-(2:I))).re=(-1:ℤ)+(-1:ℤ)*Real.sqrt 5
    rw [symm]; simpa [sub_eq_add_neg] using h2
  · change 4*(χ (-(1:I))).re=(-1:ℤ)+(1:ℤ)*Real.sqrt 5
    rw [symm]; simpa using h1
end FiveCensus
