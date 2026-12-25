import FriedmanSaddle.ProofForm
import FriedmanSaddle.ProofSaddle

/-!
The thirteen theorems, restated word for word and proved. Each `example` ties a theorem to its pinned version.
-/
namespace FriedmanSaddle.Release
open Matrix Filter Topology

/-- The column sets are increasing and pairwise distinct, so they are the twenty three-element subsets. -/
theorem tri_enum : (∀ k, StrictMono (tri k)) ∧ Function.Injective tri :=
  FriedmanSaddle.Work.tri_enum_pf

/-- The twenty minors at `A0`; none is zero. -/
theorem minor_values :
    (fun k => minor k A0) =
      ![1, 3 / 2, -1 / 2, -2, 2, -3 / 2, 1 / 2, -5 / 4, 19 / 4, -13 / 4, -1, -2, 3, -7 / 2, 5 / 2, -11 / 2,
        -11 / 2, 13 / 2, -7 / 2, 9] :=
  FriedmanSaddle.Work.minor_values_pf

theorem Qsum_A0 :
    Qsum A0 = 4435 / 16 ∧ (∑ k, (uStar k : ℝ)) = 23590337115 ∧ (∑ k, (uStar k : ℝ)) / Qsum A0 = 85106064 :=
  FriedmanSaddle.Work.Qsum_A0_pf

/-- `A0` is a critical point: the derivative along every line through `A0` vanishes. -/
theorem critical (V : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ => logL uStar (A0 + s • V)) 0 0 :=
  FriedmanSaddle.Work.critical_pf V

/-- The second derivative along the line in direction `V` is the quadratic form of `Hq`. -/
theorem hessian (V : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (deriv fun s : ℝ => logL uStar (A0 + s • V))
      (∑ a, ∑ b, vec9 V a * Hq a b * vec9 V b) 0 :=
  FriedmanSaddle.Work.hessian_pf V

theorem second_W :
    HasDerivAt (deriv fun s : ℝ => logL uStar (A0 + s • W)) (29728733173152154 / 16869853) 0 :=
  FriedmanSaddle.Work.second_W_pf

theorem second_J :
    HasDerivAt (deriv fun s : ℝ => logL uStar (A0 + s • J)) (-1309046119051123195 / 2595362) 0 :=
  FriedmanSaddle.Work.second_J_pf

/-- `Hq` is negative definite on the vectors whose last coordinate is zero. -/
theorem hess_negDef8 (v : Fin 9 → ℝ) (h8 : v 8 = 0) (hv : v ≠ 0) :
    ∑ a, ∑ b, v a * Hq a b * v b < 0 :=
  FriedmanSaddle.Work.hess_negDef8_pf v h8 hv

/-- `Hq` is nondegenerate. -/
theorem hess_nondegenerate (v : Fin 9 → ℝ) (hv : Hq *ᵥ v = 0) : v = 0 :=
  FriedmanSaddle.Work.hess_nondegenerate_pf v hv

/-- Along `W`, `A0` is a strict local minimum. -/
theorem along_W : ∀ᶠ s in 𝓝[≠] (0 : ℝ), logL uStar A0 < logL uStar (A0 + s • W) :=
  FriedmanSaddle.Work.along_W_pf

/-- Along `J`, `A0` is a strict local maximum. -/
theorem along_J : ∀ᶠ s in 𝓝[≠] (0 : ℝ), logL uStar (A0 + s • J) < logL uStar A0 :=
  FriedmanSaddle.Work.along_J_pf

theorem not_extremum : ¬ IsLocalMax (logL uStar) A0 ∧ ¬ IsLocalMin (logL uStar) A0 :=
  FriedmanSaddle.Work.not_extremum_pf

/-- `A0` is not a local maximum of the likelihood function itself. -/
theorem not_localMax_L : ¬ IsLocalMax (Lfun uStar) A0 :=
  FriedmanSaddle.Work.not_localMax_L_pf

end FriedmanSaddle.Release

example : type_of% @FriedmanSaddle.Release.tri_enum = type_of% @FriedmanSaddle.tri_enum := rfl
example : type_of% @FriedmanSaddle.Release.minor_values = type_of% @FriedmanSaddle.minor_values := rfl
example : type_of% @FriedmanSaddle.Release.Qsum_A0 = type_of% @FriedmanSaddle.Qsum_A0 := rfl
example : type_of% @FriedmanSaddle.Release.critical = type_of% @FriedmanSaddle.critical := rfl
example : type_of% @FriedmanSaddle.Release.hessian = type_of% @FriedmanSaddle.hessian := rfl
example : type_of% @FriedmanSaddle.Release.second_W = type_of% @FriedmanSaddle.second_W := rfl
example : type_of% @FriedmanSaddle.Release.second_J = type_of% @FriedmanSaddle.second_J := rfl
example : type_of% @FriedmanSaddle.Release.hess_negDef8 = type_of% @FriedmanSaddle.hess_negDef8 := rfl
example : type_of% @FriedmanSaddle.Release.hess_nondegenerate = type_of% @FriedmanSaddle.hess_nondegenerate := rfl
example : type_of% @FriedmanSaddle.Release.along_W = type_of% @FriedmanSaddle.along_W := rfl
example : type_of% @FriedmanSaddle.Release.along_J = type_of% @FriedmanSaddle.along_J := rfl
example : type_of% @FriedmanSaddle.Release.not_extremum = type_of% @FriedmanSaddle.not_extremum := rfl
example : type_of% @FriedmanSaddle.Release.not_localMax_L = type_of% @FriedmanSaddle.not_localMax_L := rfl
