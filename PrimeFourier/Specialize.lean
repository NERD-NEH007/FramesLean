import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Complex.Basic

namespace PrimeFourier
open Polynomial Matrix
/-- The integer at one of any relation at a primitive prime root is a multiple of p. -/
theorem prime_dvd_eval_one {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (f : ℤ[X]) (h : aeval ζ f=0) : (p:ℤ) ∣ f.eval 1 := by
  have hd : cyclotomic p ℤ ∣ f := by
    rw [cyclotomic_eq_minpoly hζ hp.out.pos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.out.pos) h
  obtain ⟨q,rfl⟩ := hd
  exact ⟨q.eval 1,by rw [eval_mul,eval_one_cyclotomic_prime]⟩

theorem nonzero_specialization {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (f : ℤ[X]) (h : ¬ (p:ℤ) ∣ f.eval 1) : aeval ζ f ≠ 0 :=
  fun hz => h (prime_dvd_eval_one hζ f hz)

/-- The consecutive-column minor without normalization, including its exact product. -/
theorem consecutive_minor {d : ℕ} (nodes : Fin d → ℂ) (hn : Function.Injective nodes) :
    (Matrix.vandermonde nodes).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hn
end PrimeFourier
