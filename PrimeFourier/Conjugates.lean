import PrimeFourier.Residues
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace PrimeFourier
open Polynomial Matrix Finset

def rootPower {p : ℕ} (z : ℂ) (a : Fin (p-1)) := z^(a.val+1)
private theorem exponent_lt {p : ℕ} (a : Fin (p-1)) : a.val+1<p := by have := a.isLt; omega

theorem power_inj {p : ℕ} {z : ℂ} (h : IsPrimitiveRoot z p) : Function.Injective (rootPower (p:=p) z) := by
  intro a b hab
  have he := h.pow_inj (exponent_lt a) (exponent_lt b) hab
  exact Fin.ext (by omega)

theorem power_primitive {p : ℕ} [hp : Fact p.Prime] {z : ℂ} (h : IsPrimitiveRoot z p)
    (a : Fin (p-1)) : IsPrimitiveRoot (rootPower z a) p :=
  h.pow_of_coprime _ (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (exponent_lt a))).symm

theorem product_one_sub {p : ℕ} [hp : Fact p.Prime] {z : ℂ} (h : IsPrimitiveRoot z p) :
    (∏ a : Fin (p-1), (1-rootPower z a))=p := by
  classical
  have enum : Finset.univ.image (rootPower (p:=p) z)=primitiveRoots p ℂ := by
    ext w
    rw [Finset.mem_image,mem_primitiveRoots hp.out.pos]
    constructor
    · rintro ⟨a,_,rfl⟩; exact power_primitive h a
    · intro hw
      obtain ⟨i,hi,hcop,he⟩ := h.isPrimitiveRoot_iff.mp hw
      have hn : i≠0 := by rintro rfl; simp [hp.out.ne_one] at hcop
      have hi1 : 1 ≤ i := by omega
      refine ⟨⟨i-1,by omega⟩,Finset.mem_univ _,?_⟩
      simpa [rootPower,Nat.sub_add_cancel hi1] using he
  have hc := (IsAlgClosed.splits (cyclotomic p ℂ)).eval_eq_prod_roots_of_monic (cyclotomic.monic p ℂ) 1
  rw [eval_one_cyclotomic_prime,cyclotomic.roots_eq_primitiveRoots_val,← enum,← Finset.prod_eq_multiset_prod,
    Finset.prod_image (fun _ _ _ _ he => power_inj h he)] at hc
  exact hc.symm

theorem squared_difference_product {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (u v : Fin p) (hne : u≠v) :
    ∏ a : Fin (p-1), Complex.normSq ((rootPower ζ a)^v.val-(rootPower ζ a)^u.val) = (p:ℝ)^2 := by
  let x := ζ^u.val
  let y := ζ^v.val
  have hx : x^p=1 := by rw [show x^p=(ζ^p)^u.val by simp [x,← pow_mul,Nat.mul_comm],hζ.pow_eq_one,one_pow]
  have hy : y^p=1 := by rw [show y^p=(ζ^p)^v.val by simp [y,← pow_mul,Nat.mul_comm],hζ.pow_eq_one,one_pow]
  have hx0 : x≠0 := by rintro h; simp [h,hp.out.ne_zero] at hx
  have hβ : IsPrimitiveRoot (y/x) p := by
    apply isPrimitiveRoot_of_mem_nthRootsFinset hp.out
    · apply (mem_nthRootsFinset hp.out.pos _).mpr; rw [div_pow,hx,hy,div_one]
    · intro h
      have hh := (div_eq_one_iff_eq hx0).mp h
      exact hne (Fin.ext (hζ.pow_inj v.isLt u.isLt hh).symm)
  have hprod := congrArg Complex.normSq (product_one_sub hβ)
  rw [map_prod,Complex.normSq_natCast] at hprod
  rw [sq,← hprod]
  apply Finset.prod_congr rfl
  intro a _
  let n := a.val+1
  have ax : (rootPower ζ a)^u.val=x^n := by simp [rootPower,x,n,← pow_mul,Nat.mul_comm]
  have ay : (rootPower ζ a)^v.val=y^n := by simp [rootPower,y,n,← pow_mul,Nat.mul_comm]
  have hn : Complex.normSq x=1 := by rw [Complex.normSq_eq_norm_sq,Complex.norm_eq_one_of_pow_eq_one hx hp.out.ne_zero]; norm_num
  rw [ax,ay,show y^n-x^n = -(x^n*(1-(y/x)^n)) by rw [div_pow]; field_simp; ring]
  simp [hn,rootPower,n]

end PrimeFourier
