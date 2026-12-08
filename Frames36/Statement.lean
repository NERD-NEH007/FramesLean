/-
Frames36.Statement: the pinned statement of the 1/24 bound for complex 3 x 6 matrices, M_C(3,6) = 1/24.

For a complex 3 x 6 matrix G and columns a, b, c, write N G a b c = |det G_{abc}|^2 (the 3 x 3 minor on columns a, b, c).

* `minor_bound` (bound form): if m <= N G a b c for all 20 triples a < b < c, then 24 m <= sum of the 20 values N.
  No Parseval condition and no Cauchy-Binet are used; G is any complex 3 x 6 matrix (rank < 3 is allowed: then
  every N is 0 and the bound is trivial).
* `minor_bound_min` (min form): 24 * min N <= sum N; proved here from the bound form.
* Attainment: the two-MUB matrix F0 = (1/sqrt 2) [I_3 | F_3], F_3 = (zeta^(j k) / sqrt 3), zeta = e^(2 pi i / 3), has
  every N >= 1/24 and sum N = 1; it is Parseval (F0 F0* = I).
* Cauchy-Binet for 3 x 6, so that for every Parseval F (F F* = I) the sum is 1 and min N <= 1/24; with the
  attainment this is the statement "M_C(3,6) = 1/24" in frame language (`MC36`).

Each `sorry` below is the placeholder of a pinned theorem; the proofs are in the other modules, and Release.lean ties
each released theorem to its pinned name by `rfl`. `minor_bound_min` and `triples_nonempty` are proved here. The sanity
check `triples_card` (exactly 20 triples) is in StatementChecks.lean, kept apart because its kernel `decide` is slow.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

namespace Frames36

open Matrix

/-- The 3 x 3 minor of `G` on the columns `a, b, c`, in this order. -/
noncomputable def minor (G : Matrix (Fin 3) (Fin 6) ℂ) (a b c : Fin 6) : ℂ :=
  (G.submatrix id ![a, b, c]).det

/-- `N G a b c = |det G_{abc}|^2`. -/
noncomputable def N (G : Matrix (Fin 3) (Fin 6) ℂ) (a b c : Fin 6) : ℝ :=
  Complex.normSq (minor G a b c)

/-- The 20 increasing triples `a < b < c` of column indices. -/
def triples : Finset (Fin 6 × Fin 6 × Fin 6) :=
  Finset.univ.filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)

theorem triples_nonempty : triples.Nonempty :=
  ⟨(0, 1, 2), Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩⟩

/-- The sum of `|det G_I|^2` over the 20 three-element column sets `I`. -/
noncomputable def S (G : Matrix (Fin 3) (Fin 6) ℂ) : ℝ :=
  ∑ t ∈ triples, N G t.1 t.2.1 t.2.2

/-- The least of the 20 values `|det G_I|^2`. -/
noncomputable def minN (G : Matrix (Fin 3) (Fin 6) ℂ) : ℝ :=
  triples.inf' triples_nonempty (fun t => N G t.1 t.2.1 t.2.2)

/-- **The 1/24 bound** (bound form). -/
theorem minor_bound (G : Matrix (Fin 3) (Fin 6) ℂ) (m : ℝ)
    (hm : ∀ t ∈ triples, m ≤ N G t.1 t.2.1 t.2.2) : 24 * m ≤ S G := by
  sorry

/-- **The 1/24 bound** (min form): `24 * min_I |det G_I|^2 ≤ ∑_I |det G_I|^2`. -/
theorem minor_bound_min (G : Matrix (Fin 3) (Fin 6) ℂ) : 24 * minN G ≤ S G :=
  minor_bound G (minN G) (fun _ ht => Finset.inf'_le _ ht)

/-- `zeta3 = e^(2 pi i / 3) = -1/2 + (sqrt 3 / 2) i`. -/
noncomputable def zeta3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- The two-MUB frame `F0 = (1/sqrt 2) [I_3 | F_3]` with `(F_3)_{jk} = zeta3^(j k) / sqrt 3`. -/
noncomputable def F0 : Matrix (Fin 3) (Fin 6) ℂ := fun i j =>
  if (j : ℕ) < 3 then (if (i : ℕ) = (j : ℕ) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0)
  else zeta3 ^ ((i : ℕ) * ((j : ℕ) - 3)) / ((Real.sqrt 6 : ℝ) : ℂ)

/-- Attainment, part 1: `F0` is a Parseval frame. -/
theorem F0_parseval : F0 * F0ᴴ = 1 := by
  sorry

/-- Attainment, part 2: every `|det (F0)_I|^2 ≥ 1/24`. -/
theorem F0_ge : ∀ t ∈ triples, (1 : ℝ) / 24 ≤ N F0 t.1 t.2.1 t.2.2 := by
  sorry

/-- Attainment, part 3: the sum of the 20 values is 1. -/
theorem F0_sum : S F0 = 1 := by
  sorry

/-- Cauchy-Binet for 3 x 6, `∑_I |det G_I|^2 = det (G G*)`. -/
theorem cauchyBinet (G : Matrix (Fin 3) (Fin 6) ℂ) : ((S G : ℝ) : ℂ) = (G * Gᴴ).det := by
  sorry

/-- `M_C(3,6) = 1/24` in frame language: every Parseval 3 x 6 frame has min `|det|^2 ≤ 1/24`, and `F0` attains it.
Uses `minor_bound_min`, `cauchyBinet` and the attainment. -/
theorem MC36 :
    (∀ F : Matrix (Fin 3) (Fin 6) ℂ, F * Fᴴ = 1 → minN F ≤ 1 / 24) ∧
    F0 * F0ᴴ = 1 ∧ minN F0 = 1 / 24 := by
  sorry

end Frames36
