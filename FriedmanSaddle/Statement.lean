import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.LocalExtr

/-!
An explicit saddle point of the likelihood function of the squared Grassmannian at `d = 3`, `n = 6`.

For a real `3 × 3` matrix `A`, `chart A` is the `3 × 6` matrix `[Id_3 | A]`, and `minor k A` is its maximal minor on the
`k`-th three-element column set, the column sets `tri k` listed in lexicographic order `012, 013, …, 345` (columns
numbered from `0`). For a data vector `u` of twenty natural numbers,
`Lfun u A = ∏ k, (minor k A) ^ (2 u_k) / (∑ k, (minor k A) ^ 2) ^ (∑ k, u_k)` is the likelihood function, and
`logL u A = ∑ k, u_k log (minor k A ^ 2) - (∑ k, u_k) log (∑ k, (minor k A) ^ 2)` is its logarithm wherever no minor
vanishes.

The data are explicit: the half-integer matrix `A0`, the data vector `uStar`, the direction `W` (each row sums to zero),
the all-ones matrix `J`, and the rational symmetric matrix `Hq`, the Hessian of `logL uStar` at `A0` in the coordinates
`A 0 0, A 0 1, A 0 2, A 1 0, …, A 2 2` (`vec9`). The statements: no minor vanishes at `A0` (their values are listed);
`A0` is a critical point (the derivative along every line through `A0` is zero); the second derivative along the line
in direction `V` is the quadratic form of `Hq` at `vec9 V`; it is positive along `W` and negative along `J`; `Hq` is
negative definite on the first eight coordinates and nondegenerate, so (by a count of dimensions, not formalized here)
it has one positive and eight negative eigenvalues; and `A0` is neither a local maximum nor a local minimum of
`logL uStar`, and not a local maximum of `Lfun uStar`.

Every number is exact. The statement is the theorem of the paper "An explicit saddle point for the likelihood function
of the squared Grassmannian", which answers in the negative a conjecture of Friedman on the likelihood geometry of the
squared Grassmannian. `Hq` and the second derivative along `J` were recomputed from the published data and are not
printed in that paper.

What this file does NOT contain: the conjecture itself, the counts of regions, sign vectors, local maxima or critical
points, or any statement about them; the persistence of the saddle for an open cone of data vectors; the second
critical configuration and the two local maxima in one region (computer-assisted in the source); eigenvalues or the
signature as such; any case other than `d = 3`, `n = 6` with these data.
-/
namespace FriedmanSaddle
open Matrix Filter Topology

/-- `[Id_3 | A]`. -/
noncomputable def chart (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 6) ℝ :=
  !![1, 0, 0, A 0 0, A 0 1, A 0 2;
     0, 1, 0, A 1 0, A 1 1, A 1 2;
     0, 0, 1, A 2 0, A 2 1, A 2 2]

/-- The twenty three-element column sets, increasing, in lexicographic order. -/
def tri : Fin 20 → Fin 3 → Fin 6 :=
  ![![0, 1, 2], ![0, 1, 3], ![0, 1, 4], ![0, 1, 5], ![0, 2, 3], ![0, 2, 4], ![0, 2, 5], ![0, 3, 4], ![0, 3, 5],
    ![0, 4, 5], ![1, 2, 3], ![1, 2, 4], ![1, 2, 5], ![1, 3, 4], ![1, 3, 5], ![1, 4, 5], ![2, 3, 4], ![2, 3, 5],
    ![2, 4, 5], ![3, 4, 5]]

/-- The maximal minor of `[Id_3 | A]` on the column set `tri k`. -/
noncomputable def minor (k : Fin 20) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ((chart A).submatrix id (tri k)).det

/-- The sum of the squared minors. -/
noncomputable def Qsum (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ k, minor k A ^ 2

/-- The logarithm of the likelihood function (Lean's `Real.log` is `0` at `0`; only points with nonzero minors
matter here). -/
noncomputable def logL (u : Fin 20 → ℕ) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ k, (u k : ℝ) * Real.log (minor k A ^ 2) - (∑ k, (u k : ℝ)) * Real.log (Qsum A)

/-- The likelihood function. -/
noncomputable def Lfun (u : Fin 20 → ℕ) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (∏ k, minor k A ^ (2 * u k)) / Qsum A ^ (∑ k, u k)

/-- The data vector, indexed like `tri`. -/
def uStar : Fin 20 → ℕ :=
  ![2824533072, 23297040, 23297040, 116485200, 23297040, 23297040, 21895404, 1040905575, 23297040, 23297040,
    23297040, 23297040, 23297040, 652317120, 1198217470, 1070662934, 347762382, 3600013703, 2131829539,
    10376041356]

/-- The critical point: `(1/2) [[-2, -4, 6], [-4, 3, -1], [3, -1, -4]]`. -/
noncomputable def A0 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, -2, 3;
     -2, 3 / 2, -1 / 2;
     3 / 2, -1 / 2, -2]

/-- A direction in which `logL uStar` increases. -/
noncomputable def W : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-4, 3, 1;
     2, 2, -4;
     1, -3, 2]

/-- The all-ones matrix, a direction in which `logL uStar` decreases. -/
noncomputable def J : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 1;
     1, 1, 1;
     1, 1, 1]

/-- The nine entries of a `3 × 3` matrix, row by row. -/
def vec9 (V : Matrix (Fin 3) (Fin 3) ℝ) : Fin 9 → ℝ :=
  ![V 0 0, V 0 1, V 0 2, V 1 0, V 1 1, V 1 2, V 2 0, V 2 1, V 2 2]

/-- The Hessian of `logL uStar` at `A0` in the coordinates `vec9`. -/
noncomputable def Hq : Matrix (Fin 9) (Fin 9) ℝ :=
  !![-10128970773964253 / 1775774, -2764889161884919 / 682990, -441956208930881 / 115310, -2800508139515033 / 634205, -198672463007639 / 48785, -157359313606103 / 57655, -228603645799073 / 31045, -32835221076691 / 6209, -20334064360663 / 4435;
     -2764889161884919 / 682990, -4255578491063101 / 682990, -254760083917169 / 62090, -162666792498479 / 48785, -1962161967479867 / 341495, -111648318667943 / 31045, -33853181038591 / 6209, -51448616802913 / 6209, -4156688344745 / 887;
     -441956208930881 / 115310, -254760083917169 / 62090, -3504607567373611 / 807170, -179744247879103 / 57655, -128362042140823 / 31045, -1434634544851421 / 403585, -23118237917243 / 4435, -5044505186593 / 887, -22300026002491 / 4435;
     -2800508139515033 / 634205, -162666792498479 / 48785, -179744247879103 / 57655, -94491836572388258 / 12049895, -340535858805266 / 48785, -5756495663243318 / 1095445, -133264735107214 / 16853, -6349598037382 / 887, -76482403647086 / 16853;
     -198672463007639 / 48785, -1962161967479867 / 341495, -128362042140823 / 31045, -340535858805266 / 48785, -52291550445429714 / 4439435, -2757656100188186 / 403585, -7120356410638 / 887, -133599194051914 / 11531, -67832067910742 / 11531;
     -157359313606103 / 57655, -111648318667943 / 31045, -1434634544851421 / 403585, -5756495663243318 / 1095445, -2757656100188186 / 403585, -49261639701690466 / 7668115, -89106266391398 / 16853, -65121994174502 / 11531, -1134806808992206 / 219089;
     -228603645799073 / 31045, -33853181038591 / 6209, -23118237917243 / 4435, -133264735107214 / 16853, -7120356410638 / 887, -89106266391398 / 16853, -8713631208071418 / 589855, -78082605823034 / 6209, -730531048834358 / 84265;
     -32835221076691 / 6209, -51448616802913 / 6209, -5044505186593 / 887, -6349598037382 / 887, -133599194051914 / 11531, -65121994174502 / 11531, -78082605823034 / 6209, -1563983670256718 / 80717, -111677731051486 / 11531;
     -20334064360663 / 4435, -4156688344745 / 887, -22300026002491 / 4435, -76482403647086 / 16853, -67832067910742 / 11531, -1134806808992206 / 219089, -730531048834358 / 84265, -111677731051486 / 11531, -9786067009360198 / 1095445]

/-! ### 1: the point and its minors -/

/-- The column sets are increasing and pairwise distinct, so they are the twenty three-element subsets. -/
theorem tri_enum : (∀ k, StrictMono (tri k)) ∧ Function.Injective tri := by sorry

/-- The twenty minors at `A0`; none is zero. -/
theorem minor_values :
    (fun k => minor k A0) =
      ![1, 3 / 2, -1 / 2, -2, 2, -3 / 2, 1 / 2, -5 / 4, 19 / 4, -13 / 4, -1, -2, 3, -7 / 2, 5 / 2, -11 / 2,
        -11 / 2, 13 / 2, -7 / 2, 9] := by sorry

theorem Qsum_A0 :
    Qsum A0 = 4435 / 16 ∧ (∑ k, (uStar k : ℝ)) = 23590337115 ∧ (∑ k, (uStar k : ℝ)) / Qsum A0 = 85106064 := by sorry

/-! ### 2: first and second derivatives -/

/-- `A0` is a critical point: the derivative along every line through `A0` vanishes. -/
theorem critical (V : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ => logL uStar (A0 + s • V)) 0 0 := by sorry

/-- The second derivative along the line in direction `V` is the quadratic form of `Hq`. -/
theorem hessian (V : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (deriv fun s : ℝ => logL uStar (A0 + s • V))
      (∑ a, ∑ b, vec9 V a * Hq a b * vec9 V b) 0 := by sorry

theorem second_W :
    HasDerivAt (deriv fun s : ℝ => logL uStar (A0 + s • W)) (29728733173152154 / 16869853) 0 := by sorry

theorem second_J :
    HasDerivAt (deriv fun s : ℝ => logL uStar (A0 + s • J)) (-1309046119051123195 / 2595362) 0 := by sorry

/-! ### 3: the Hessian matrix -/

/-- `Hq` is negative definite on the vectors whose last coordinate is zero. -/
theorem hess_negDef8 (v : Fin 9 → ℝ) (h8 : v 8 = 0) (hv : v ≠ 0) :
    ∑ a, ∑ b, v a * Hq a b * v b < 0 := by sorry

/-- `Hq` is nondegenerate. -/
theorem hess_nondegenerate (v : Fin 9 → ℝ) (hv : Hq *ᵥ v = 0) : v = 0 := by sorry

/-! ### 4: a saddle -/

/-- Along `W`, `A0` is a strict local minimum. -/
theorem along_W : ∀ᶠ s in 𝓝[≠] (0 : ℝ), logL uStar A0 < logL uStar (A0 + s • W) := by sorry

/-- Along `J`, `A0` is a strict local maximum. -/
theorem along_J : ∀ᶠ s in 𝓝[≠] (0 : ℝ), logL uStar (A0 + s • J) < logL uStar A0 := by sorry

theorem not_extremum : ¬ IsLocalMax (logL uStar) A0 ∧ ¬ IsLocalMin (logL uStar) A0 := by sorry

/-- `A0` is not a local maximum of the likelihood function itself. -/
theorem not_localMax_L : ¬ IsLocalMax (Lfun uStar) A0 := by sorry

end FriedmanSaddle
