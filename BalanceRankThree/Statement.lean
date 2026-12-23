import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
The balance law is not sufficient at real rank three.

The balance law (module `BalanceLaw`, theorem `exists_balanced_of_isLocalMaxOn`) says that at a local maximizer of the
least squared maximal minor on the Parseval frames, the orthogonal projection onto the row space is a tie-weighted average
of the oblique projections `E_T F_T⁻¹ F`. At rank two balance also implies global optimality (pen and paper). Here, at
rank three, a balanced real `3 × 6` frame with positive weights on its ties is NOT a global maximizer.

The definitions `minor`, `least`, `oblique`, `IsTieWeight`, `average`, `Balanced` and `parseval` are verbatim copies of
those in `BalanceLaw` (its Statement file), so the contrast is literal. For frames that are not Parseval, `leastShare`
divides by `det (F Fᴴ)` and `GBalanced` uses the projection `Fᴴ (F Fᴴ)⁻¹ F`; both are invariant under `F ↦ G F`
(`gl_invariant`) and agree with `least` and `Balanced` on Parseval frames (`parseval_reduction`). The two concrete frames
have integer entries; their Parseval normalizations carry the result to `parseval ℝ 3 6` (`not_sufficient`).
-/
namespace BalanceRankThree
open Matrix

/-! ### Verbatim copies of the `BalanceLaw` definitions -/

variable {𝕂 : Type*} [RCLike 𝕂] {r m n : ℕ}

noncomputable instance : Fintype (Fin r ↪o Fin n) := Fintype.ofFinite _

/-- Squared absolute minor on the columns `c`. -/
noncomputable def minor (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) : ℝ :=
  ‖(F.submatrix id c).det‖ ^ 2

/-- The least squared minor. -/
noncomputable def least (F : Matrix (Fin r) (Fin n) 𝕂) : ℝ := ⨅ c : Fin r ↪o Fin n, minor F c

/-- `E_T F_T⁻¹ F`: the oblique projection onto the coordinates `c` with the kernel of `F` (when `F_T` is invertible). -/
noncomputable def oblique (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) : Matrix (Fin n) (Fin n) 𝕂 :=
  (1 : Matrix (Fin n) (Fin n) 𝕂).submatrix id c * (F.submatrix id c)⁻¹ * F

/-- Nonnegative weights of total mass one, supported on the tied (least) minors. -/
def IsTieWeight (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) : Prop :=
  (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧ ∀ c, w c ≠ 0 → minor F c = least F

/-- The weighted average of the oblique projections. -/
noncomputable def average (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) : Matrix (Fin n) (Fin n) 𝕂 :=
  ∑ c, (w c : 𝕂) • oblique F c

/-- Balance: the orthogonal projection onto the row space is a tie-weighted average of oblique projections. -/
def Balanced (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) : Prop :=
  IsTieWeight F w ∧ average F w = Fᴴ * F

/-- Parseval frames. -/
def parseval (𝕂 : Type*) [RCLike 𝕂] (r n : ℕ) : Set (Matrix (Fin r) (Fin n) 𝕂) := {F | F * Fᴴ = 1}

/-! ### Real frames that need not be Parseval -/

/-- The orthogonal projection onto the row space, `Fᴴ (F Fᴴ)⁻¹ F`. -/
noncomputable def proj (F : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := Fᴴ * (F * Fᴴ)⁻¹ * F

/-- The least share: the least squared minor divided by `det (F Fᴴ)`. -/
noncomputable def leastShare (F : Matrix (Fin r) (Fin n) ℝ) : ℝ := least F / (F * Fᴴ).det

/-- Balance for a frame that need not be Parseval. -/
def GBalanced (F : Matrix (Fin r) (Fin n) ℝ) (w : (Fin r ↪o Fin n) → ℝ) : Prop :=
  IsTieWeight F w ∧ average F w = proj F

/-- The columns used by `c`. -/
def cols (c : Fin r ↪o Fin n) : Finset (Fin n) := Finset.univ.image c

/-! ### The two frames -/

/-- The balanced frame: least share `1/72`, tied at the six cyclically consecutive column triples. -/
def hexFrame : Matrix (Fin 3) (Fin 6) ℝ :=
  !![1, 1, 1, 1, 1, 1;
     0, 1, 2, 2, 1, 0;
     0, 0, 1, 2, 2, 1]

/-- An integer frame with a larger least share; its columns are `(0,5,8), (0,5,-8), (5,8,0), (5,-8,0), (8,0,5),
(-8,0,5)`. -/
def intFrame : Matrix (Fin 3) (Fin 6) ℝ :=
  !![0, 0, 5, 5, 8, -8;
     5, 5, 8, -8, 0, 0;
     8, -8, 0, 0, 5, 5]

/-- The six cyclically consecutive triples of `Fin 6`. -/
def consec : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {3, 4, 5}, {0, 4, 5}, {0, 1, 5}}

/-- Weight `1/6` on each consecutive triple. -/
noncomputable def hexWeight (c : Fin 3 ↪o Fin 6) : ℝ := if cols c ∈ consec then 1 / 6 else 0

/-! ### 1: the balanced frame -/

theorem hex_minor_ne_zero (c : Fin 3 ↪o Fin 6) : minor hexFrame c ≠ 0 := by sorry

theorem hex_leastShare : leastShare hexFrame = 1 / 72 := by sorry

/-- The ties are exactly the six consecutive triples. -/
theorem hex_ties (c : Fin 3 ↪o Fin 6) : minor hexFrame c = least hexFrame ↔ cols c ∈ consec := by sorry

/-! ### 2: balance, with unique weights -/

theorem hex_balanced : GBalanced hexFrame hexWeight := by sorry

theorem hex_weight_unique (w : (Fin 3 ↪o Fin 6) → ℝ) (hw : GBalanced hexFrame w) : w = hexWeight := by sorry

/-! ### 3: a better frame -/

theorem int_leastShare : leastShare intFrame = 149769 / 5639752 := by sorry

theorem hex_lt_int : leastShare hexFrame < leastShare intFrame := by sorry

/-! ### Invariance and the Parseval case -/

theorem gl_invariant (F : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin r) (Fin r) ℝ) (hG : G.det ≠ 0)
    (hF : (F * Fᴴ).det ≠ 0) :
    leastShare (G * F) = leastShare F ∧ (∀ c, minor (G * F) c = least (G * F) ↔ minor F c = least F) ∧
      ∀ w, GBalanced (G * F) w ↔ GBalanced F w := by sorry

theorem parseval_reduction (F : Matrix (Fin r) (Fin n) ℝ) (hF : F ∈ parseval ℝ r n) :
    leastShare F = least F ∧ ∀ w, GBalanced F w ↔ Balanced F w := by sorry

theorem exists_parseval_normalization (F : Matrix (Fin r) (Fin n) ℝ) (hF : (F * Fᴴ).det ≠ 0) :
    ∃ G : Matrix (Fin r) (Fin r) ℝ, G.det ≠ 0 ∧ G * F ∈ parseval ℝ r n := by sorry

/-! ### 4: balance is not sufficient at rank three -/

/-- A Parseval `3 × 6` frame, balanced with positive weight on every tie and with no other balancing weights, whose least
squared minor `1/72` is beaten by another Parseval frame (`149769/5639752`). Compare
`BalanceLaw.exists_balanced_of_isLocalMaxOn`. -/
theorem not_sufficient :
    ∃ F ∈ parseval ℝ 3 6, least F = 1 / 72 ∧
      (∃ w, Balanced F w ∧ (∀ c, minor F c = least F → 0 < w c) ∧ ∀ w', Balanced F w' → w' = w) ∧
      ∃ F' ∈ parseval ℝ 3 6, least F' = 149769 / 5639752 ∧ least F < least F' := by sorry

end BalanceRankThree
