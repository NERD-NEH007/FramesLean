import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.LocalExtr

/-!
First-order balance at a local maximizer of the least maximal minor of a Parseval frame.
-/
namespace BalanceLaw
open Matrix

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

/-- Parseval frames with the all-ones vector in the row space. -/
def closedParseval (𝕂 : Type*) [RCLike 𝕂] (r n : ℕ) : Set (Matrix (Fin r) (Fin n) 𝕂) :=
  {F | F * Fᴴ = 1 ∧ (Fᴴ * F) *ᵥ 1 = 1}

/-! ### V1: algebraic consequences of balance (no analysis) -/

theorem oblique_idempotent (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) (h : (F.submatrix id c).det ≠ 0) :
    oblique F c * oblique F c = oblique F c := by sorry

/-- Diagonal form: the leverage of column `i` is the weight of the ties through `i`. -/
theorem leverage_eq_weight (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hp : 0 < least F)
    (hb : Balanced F w) (i : Fin n) [DecidablePred fun c : Fin r ↪o Fin n => i ∈ Set.range c] :
    (Fᴴ * F) i i = ((∑ c ∈ Finset.univ.filter (fun c : Fin r ↪o Fin n => i ∈ Set.range c), w c : ℝ) : 𝕂) := by sorry

/-- Complementary columns give adjoint complementary projections. -/
theorem oblique_compl (F : Matrix (Fin r) (Fin n) 𝕂) (G : Matrix (Fin m) (Fin n) 𝕂) (hF : F * Fᴴ = 1)
    (hG : G * Gᴴ = 1) (hFG : Fᴴ * F + Gᴴ * G = 1) (c : Fin r ↪o Fin n) (d : Fin m ↪o Fin n)
    (hcd : Set.range d = (Set.range c)ᶜ) (h : (F.submatrix id c).det ≠ 0) :
    (G.submatrix id d).det ≠ 0 ∧ oblique G d = (1 - oblique F c)ᴴ := by sorry

/-! ### V2: the averaging identity over ALL column sets (known; volume sampling) -/

theorem average_all (F : Matrix (Fin r) (Fin n) 𝕂) (hF : F * Fᴴ = 1) :
    average F (minor F) = Fᴴ * F := by sorry

/-! ### V3: the balance law -/

theorem exists_balanced_of_isLocalMaxOn (F : Matrix (Fin r) (Fin n) 𝕂) (hF : F ∈ parseval 𝕂 r n)
    (hp : 0 < least F) (hmax : IsLocalMaxOn least (parseval 𝕂 r n) F) : ∃ w, Balanced F w := by sorry

/-! ### V4: the closed slice -/

theorem exists_closed_balance (F : Matrix (Fin r) (Fin n) 𝕂) (hF : F ∈ closedParseval 𝕂 r n)
    (hp : 0 < least F) (hmax : IsLocalMaxOn least (closedParseval 𝕂 r n) F) :
    ∃ w, IsTieWeight F w ∧ ∀ v : Fin n → 𝕂, (Fᴴ * F) *ᵥ v = v → ∑ i, v i = 0 → average F w *ᵥ v = v := by sorry

end BalanceLaw
