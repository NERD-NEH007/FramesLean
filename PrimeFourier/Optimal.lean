import PrimeFourier.Conjugates
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Intervals

namespace PrimeFourier
open Polynomial Matrix Finset
noncomputable def reference {p d : ℕ} (r : Fin d ↪ Fin p) (z : ℂ) :=
  Complex.normSq (vandermonde fun i => z^(r i).val).det
noncomputable def volume {p d : ℕ} (r c : Fin d ↪ Fin p) (z : ℂ) :=
  Complex.normSq ((Matrix.of fun i j : Fin d => z^((r i).val*(c j).val)).det)

private theorem ref_invariant {p d : ℕ} [Fact p.Prime] (h3 : p%4=3) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (r : Fin d ↪ Fin p) (hr : StableRows r) (a : Fin (p-1)) :
    reference r (rootPower ζ a)=reference r ζ := by
  have hn : ((a.val+1:ℕ):ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    apply Nat.not_dvd_of_pos_of_lt (by omega)
    have := a.isLt; omega
  simpa [reference,Matrix.vandermonde,rootPower,pow_mul] using stable_invariant h3 hζ r hr Fin.val (a.val+1) hn

theorem stable_floor {p d : ℕ} [hp : Fact p.Prime] (h3 : p%4=3) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (r c : Fin d ↪ Fin p) (hr : StableRows r) :
    reference r ζ ≤ volume r c ζ := by
  apply progression_floor (n:=p-1) (by have := hp.out.two_le; omega) (cyclotomic p ℤ)
    (cyclotomic.monic _ _) (by rw [natDegree_cyclotomic,Nat.totient_prime hp.out]) (rootPower ζ)
    (power_inj hζ) (fun i => by rw [cyclotomic_eq_minpoly (power_primitive hζ i) hp.out.pos]; exact minpoly.aeval _ _) r c
  · exact Complex.normSq_pos.mpr (prime_fourier_minor hζ r c)
  · apply Complex.normSq_pos.mpr
    exact Matrix.det_vandermonde_ne_zero_iff.mpr fun i j h => r.injective (Fin.ext (hζ.pow_inj (r i).isLt (r j).isLt h))
  · intro a
    apply stable_invariant h3 hζ r hr (fun j => (c j).val) (a.val+1)
    rw [Ne,ZMod.natCast_eq_zero_iff]
    apply Nat.not_dvd_of_pos_of_lt (by omega)
    have := a.isLt; omega
  · exact ref_invariant h3 hζ r hr

theorem residue_floor {p d : ℕ} [hp : Fact p.Prime] (h3 : p%4=3) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (r c : Fin d ↪ Fin p) (hr : ResidueRows r) :
    reference r ζ ≤ volume r c ζ :=
  stable_floor h3 hζ r c (stable_of_residue hr)

theorem stable_reference {p d k : ℕ} [hp : Fact p.Prime] (h3 : p%4=3)
    (hcount : d*(d-1)=k*(p-1)) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (r : Fin d ↪ Fin p) (hr : StableRows r) : reference r ζ=(p:ℝ)^k := by
  have hpp : p-1≠0 := by omega
  apply (pow_left_inj₀ (Complex.normSq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _) hpp).mp
  calc (reference r ζ)^(p-1) = ∏ a : Fin (p-1), reference r (rootPower ζ a) := by
          simp [ref_invariant h3 hζ r hr]
       _ = ∏ i : Fin d, ∏ j ∈ Ioi i, ∏ a : Fin (p-1),
                Complex.normSq ((rootPower ζ a)^(r j).val-(rootPower ζ a)^(r i).val) := by
          simp only [reference,Matrix.det_vandermonde,map_prod]
          rw [Finset.prod_comm]
          exact Finset.prod_congr rfl fun i _ => Finset.prod_comm
       _ = ∏ i : Fin d, ∏ _ ∈ Ioi i, (p:ℝ)^2 := by
          apply Finset.prod_congr rfl
          intro i _
          apply Finset.prod_congr rfl
          intro j hj
          exact squared_difference_product hζ (r i) (r j) (r.injective.ne (Finset.mem_Ioi.mp hj).ne)
       _ = ((p:ℝ)^k)^(p-1) := by
          simp only [Finset.prod_const,Fin.card_Ioi,← pow_mul,Finset.prod_pow_eq_pow_sum]
          congr 1
          have he : ∑ i : Fin d, (d-1-i.val) = ∑ i : Fin d, i.val := by
            simpa only [Fin.revPerm_apply,Fin.val_rev,Nat.add_comm _ 1,Nat.sub_add_eq] using
              (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin d)) Fin.val)
          rw [← Finset.mul_sum,he,Fin.sum_univ_eq_sum_range (fun n : ℕ => n)]
          have hh := Finset.sum_range_id_mul_two d
          rw [mul_comm 2,hh,hcount]
theorem reference_value {p k : ℕ} [hp : Fact p.Prime] (hpk : p=4*k+3) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (r : Fin (2*k+1) ↪ Fin p) (hr : ResidueRows r) :
    reference r ζ=(p:ℝ)^k := by
  apply stable_reference (by omega) _ hζ r (stable_of_residue hr)
  rw [hpk,show 2*k+1-1=2*k by omega,show 4*k+3-1=4*k+2 by omega]
  ring
end PrimeFourier
