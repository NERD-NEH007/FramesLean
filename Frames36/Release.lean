/-
Frames36.Release: the seven theorems of `Frames36/Statement.lean`, restated word for word under `Frames36.Release`,
each tied to the pinned statement by `rfl` on its type, and closed by the proofs of the other modules.
Statement.lean keeps its own `sorry`s (`#print axioms` on the pinned names shows them, which is
the audit's built-in check). The axiom audit (AxiomAudit.lean) runs on the names below.
-/
import Frames36.Cauchy

namespace Frames36.Release
open Frames36 Matrix

/-- **The 1/24 bound** (bound form). -/
theorem minor_bound (G : Matrix (Fin 3) (Fin 6) ℂ) (m : ℝ)
    (hm : ∀ t ∈ triples, m ≤ N G t.1 t.2.1 t.2.2) : 24 * m ≤ S G :=
  minor_bound_proof G m hm

/-- **The 1/24 bound** (min form): `24 * min_I |det G_I|^2 ≤ ∑_I |det G_I|^2`. -/
theorem minor_bound_min (G : Matrix (Fin 3) (Fin 6) ℂ) : 24 * minN G ≤ S G :=
  minor_bound G (minN G) (fun _ ht => Finset.inf'_le _ ht)

/-- Attainment, part 1: `F0` is a Parseval frame. -/
theorem F0_parseval : F0 * F0ᴴ = 1 :=
  F0_parseval_proof

/-- Attainment, part 2: every `|det (F0)_I|^2 ≥ 1/24`. -/
theorem F0_ge : ∀ t ∈ triples, (1 : ℝ) / 24 ≤ N F0 t.1 t.2.1 t.2.2 :=
  F0_ge_proof

/-- Attainment, part 3: the sum of the 20 values is 1. -/
theorem F0_sum : S F0 = 1 :=
  F0_sum_proof

/-- Cauchy-Binet for 3 x 6, `∑_I |det G_I|^2 = det (G G*)`. -/
theorem cauchyBinet (G : Matrix (Fin 3) (Fin 6) ℂ) : ((S G : ℝ) : ℂ) = (G * Gᴴ).det :=
  cauchyBinet_proof G

/-- `M_C(3,6) = 1/24` in frame language. -/
theorem MC36 :
    (∀ F : Matrix (Fin 3) (Fin 6) ℂ, F * Fᴴ = 1 → minN F ≤ 1 / 24) ∧
    F0 * F0ᴴ = 1 ∧ minN F0 = 1 / 24 :=
  MC36_proof

example : (type_of% @Frames36.Release.minor_bound) = (type_of% @Frames36.minor_bound) := rfl
example : (type_of% @Frames36.Release.minor_bound_min) = (type_of% @Frames36.minor_bound_min) := rfl
example : (type_of% @Frames36.Release.F0_parseval) = (type_of% @Frames36.F0_parseval) := rfl
example : (type_of% @Frames36.Release.F0_ge) = (type_of% @Frames36.F0_ge) := rfl
example : (type_of% @Frames36.Release.F0_sum) = (type_of% @Frames36.F0_sum) := rfl
example : (type_of% @Frames36.Release.cauchyBinet) = (type_of% @Frames36.cauchyBinet) := rfl
example : (type_of% @Frames36.Release.MC36) = (type_of% @Frames36.MC36) := rfl

end Frames36.Release
