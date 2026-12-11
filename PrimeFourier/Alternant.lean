import PrimeFourier.Specialize
import Mathlib.Algebra.Polynomial.Div

namespace PrimeFourier
open Polynomial Matrix Finset

theorem binomial_det_ne_zero {p d : ℕ} [Fact p.Prime] (c : Fin d ↪ Fin p) :
    (Matrix.of fun i j : Fin d => ((c j).val.choose i.val : ZMod p)).det ≠ 0 := by
  let v (j : Fin d) : ZMod p := (c j).val
  have hv : Function.Injective v := by
    intro i j he
    apply c.injective
    apply Fin.ext
    simpa only [v,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (c i).isLt,
      Nat.mod_eq_of_lt (c j).isLt] using he
  have hd := det_eval_matrixOfPolynomials_eq_det_vandermonde v
    (fun i => descPochhammer (ZMod p) i.val) (fun i => descPochhammer_natDegree _ _)
    (fun i => monic_descPochhammer _ _)
  have he : Matrix.of (fun i j : Fin d => (descPochhammer (ZMod p) j.val).eval (v i)) =
      Matrix.of (fun i j : Fin d => (j.val.factorial : ZMod p)*((c i).val.choose j.val : ZMod p)) := by
    ext i j
    simp [v,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose]
  have hm := Matrix.det_mul_row (fun j : Fin d => (j.val.factorial:ZMod p))
    (Matrix.of fun i j : Fin d => ((c i).val.choose j.val : ZMod p))
  simp only [Matrix.of_apply] at hm
  rw [he,hm] at hd
  intro hz
  have ht := Matrix.det_transpose (Matrix.of fun i j : Fin d => ((c j).val.choose i.val : ZMod p))
  change (Matrix.of fun i j : Fin d => ((c i).val.choose j.val : ZMod p)).det = _ at ht
  rw [ht,hz,mul_zero] at hd
  exact (Matrix.det_vandermonde_ne_zero_iff.mpr hv) hd

/-- Quotient alternant over the polynomial ring in the primitive root parameter. -/
noncomputable def nodes {p d : ℕ} (r : Fin d ↪ Fin p) (i : Fin d) : ℤ[X] := X^(r i).val-1
noncomputable def modulus {p d : ℕ} (r : Fin d ↪ Fin p) : (ℤ[X])[X] := ∏ i, (X-C (nodes r i))
noncomputable def remainder {p d : ℕ} (r c : Fin d ↪ Fin p) (j : Fin d) : (ℤ[X])[X] :=
  (X+1)^(c j).val %ₘ modulus r
noncomputable def quotientMatrix {p d : ℕ} (r c : Fin d ↪ Fin p) : Matrix (Fin d) (Fin d) ℤ[X] :=
  Matrix.of fun i j => (remainder r c j).coeff i.val

private theorem modulus_monic {p d : ℕ} (r : Fin d ↪ Fin p) : (modulus r).Monic :=
  Polynomial.monic_prod_X_sub_C _ _

theorem alternant_factor {p d : ℕ} (r c : Fin d ↪ Fin p) :
    (Matrix.of fun i j : Fin d => (X:ℤ[X])^((r i).val*(c j).val)) =
      vandermonde (nodes r) * quotientMatrix r c := by
  ext1 i j
  have deg : (remainder r c j).natDegree < d := by
    have hm : (modulus r).natDegree=d := by simp [modulus]
    refine lt_of_lt_of_eq ?_ hm
    apply Polynomial.natDegree_modByMonic_lt _ (modulus_monic r)
    intro he
    rw [he,natDegree_one] at hm
    have := i.isLt
    omega
  have root : (modulus r).eval (nodes r i)=0 := by
    simp only [modulus,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have he : (remainder r c j).eval (nodes r i)=(X:ℤ[X])^((r i).val*(c j).val) := by
    unfold remainder
    rw [modByMonic_eq_sub_mul_div,eval_sub,eval_mul,root,zero_mul,sub_zero]
    simp [nodes,pow_mul]
  rw [Matrix.of_apply,← he,Matrix.mul_apply]
  change (remainder r c j).eval (nodes r i) = ∑ k : Fin d, nodes r i^k.val*(remainder r c j).coeff k.val
  rw [eval_eq_sum_range' deg,← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem at_one {p d : ℕ} (r c : Fin d ↪ Fin p) (i j : Fin d) :
    (quotientMatrix r c i j).eval 1=(c j).val.choose i.val := by
  let e := Polynomial.evalRingHom (1:ℤ)
  have hq : (modulus r).map e=X^d := by
    unfold modulus
    rw [Polynomial.map_prod]
    simp [nodes,e]
  change e ((remainder r c j).coeff i.val) = _
  rw [← coeff_map]
  unfold remainder
  rw [map_modByMonic e (modulus_monic r),hq,modByMonic_eq_sub_mul_div,coeff_sub,coeff_X_pow_mul',if_neg i.isLt.not_ge,sub_zero]
  simp [coeff_X_add_one_pow]

/-- Every square minor of a prime Fourier matrix is nonzero. -/
theorem prime_fourier_minor {p d : ℕ} [hp : Fact p.Prime] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (r c : Fin d ↪ Fin p) :
    (Matrix.of fun i j : Fin d => ζ^((r i).val*(c j).val)).det ≠ 0 := by
  let B := quotientMatrix r c
  have hq : ¬ (p:ℤ) ∣ B.det.eval 1 := by
    intro h
    have hh : ((B.det.eval 1 : ℤ): ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h
    let φ := (Int.castRingHom (ZMod p)).comp (Polynomial.evalRingHom (1:ℤ))
    change φ B.det=0 at hh
    rw [RingHom.map_det] at hh
    have he : B.map φ=Matrix.of (fun i j : Fin d => ((c j).val.choose i.val : ZMod p)) := by
      ext i j
      simp [φ,B,at_one, Matrix.map_apply]
    exact binomial_det_ne_zero c (he ▸ hh)
  let ψ := (Polynomial.aeval ζ : ℤ[X] →ₐ[ℤ] ℂ).toRingHom
  have hs : ψ B.det≠0 := nonzero_specialization hζ B.det hq
  have vi : Function.Injective (fun i => ζ^(r i).val-1) := by
    intro i j he
    exact r.injective (Fin.ext (hζ.pow_inj (r i).isLt (r j).isLt (sub_left_injective he)))
  have hv : ψ (vandermonde (nodes r)).det ≠ 0 := by
    rw [RingHom.map_det]
    convert! (Matrix.det_vandermonde_ne_zero_iff.mpr vi) using 2
    ext i j
    simp [ψ,nodes,vandermonde_apply]
  have hf := congrArg (fun M : Matrix (Fin d) (Fin d) ℤ[X] => ψ M.det) (alternant_factor r c)
  rw [Matrix.det_mul,map_mul,RingHom.map_det ψ (Matrix.of _)] at hf
  have he : (Matrix.of (fun i j : Fin d => (X:ℤ[X])^((r i).val*(c j).val))).map ψ =
      Matrix.of (fun i j : Fin d => ζ^((r i).val*(c j).val)) := by ext; simp [ψ]
  change (ψ.mapMatrix _)=_ at he
  rw [he] at hf
  exact hf.symm ▸ mul_ne_zero hv hs

end PrimeFourier
