import BalanceLaw.Statement
import BalanceLaw.Proof

/-!
The six theorems pinned in `BalanceLaw/Statement.lean`, each restated word for word and proved from
`BalanceLaw/Proof.lean`. After each one, an example checks with `rfl` that the released theorem has the type of the pinned one.
-/

namespace BalanceLaw.Release
open Matrix BalanceLaw

universe u

variable {𝕂 : Type*} [RCLike 𝕂] {r m n : ℕ}

theorem oblique_idempotent (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) (h : (F.submatrix id c).det ≠ 0) :
    oblique F c * oblique F c = oblique F c :=
  BalanceLaw.Proof.oblique_idempotent F c h

example : type_of% @BalanceLaw.Release.oblique_idempotent.{u} = type_of% @BalanceLaw.oblique_idempotent.{u} := rfl

/-- Diagonal form: the leverage of column `i` is the weight of the ties through `i`. -/
theorem leverage_eq_weight (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hp : 0 < least F)
    (hb : Balanced F w) (i : Fin n) [DecidablePred fun c : Fin r ↪o Fin n => i ∈ Set.range c] :
    (Fᴴ * F) i i = ((∑ c ∈ Finset.univ.filter (fun c : Fin r ↪o Fin n => i ∈ Set.range c), w c : ℝ) : 𝕂) :=
  BalanceLaw.Proof.leverage_eq_weight F w hp hb i

example : type_of% @BalanceLaw.Release.leverage_eq_weight.{u} = type_of% @BalanceLaw.leverage_eq_weight.{u} := rfl

/-- Complementary columns give adjoint complementary projections. -/
theorem oblique_compl (F : Matrix (Fin r) (Fin n) 𝕂) (G : Matrix (Fin m) (Fin n) 𝕂) (hF : F * Fᴴ = 1)
    (hG : G * Gᴴ = 1) (hFG : Fᴴ * F + Gᴴ * G = 1) (c : Fin r ↪o Fin n) (d : Fin m ↪o Fin n)
    (hcd : Set.range d = (Set.range c)ᶜ) (h : (F.submatrix id c).det ≠ 0) :
    (G.submatrix id d).det ≠ 0 ∧ oblique G d = (1 - oblique F c)ᴴ :=
  BalanceLaw.Proof.oblique_compl F G hF hG hFG c d hcd h

example : type_of% @BalanceLaw.Release.oblique_compl.{u} = type_of% @BalanceLaw.oblique_compl.{u} := rfl

theorem average_all (F : Matrix (Fin r) (Fin n) 𝕂) (hF : F * Fᴴ = 1) :
    average F (minor F) = Fᴴ * F :=
  BalanceLaw.Proof.average_all F hF

example : type_of% @BalanceLaw.Release.average_all.{u} = type_of% @BalanceLaw.average_all.{u} := rfl

theorem exists_balanced_of_isLocalMaxOn (F : Matrix (Fin r) (Fin n) 𝕂) (hF : F ∈ parseval 𝕂 r n)
    (hp : 0 < least F) (hmax : IsLocalMaxOn least (parseval 𝕂 r n) F) : ∃ w, Balanced F w :=
  BalanceLaw.Proof.exists_balanced_of_isLocalMaxOn F hF hp hmax

example : type_of% @BalanceLaw.Release.exists_balanced_of_isLocalMaxOn.{u} = type_of% @BalanceLaw.exists_balanced_of_isLocalMaxOn.{u} := rfl

theorem exists_closed_balance (F : Matrix (Fin r) (Fin n) 𝕂) (hF : F ∈ closedParseval 𝕂 r n)
    (hp : 0 < least F) (hmax : IsLocalMaxOn least (closedParseval 𝕂 r n) F) :
    ∃ w, IsTieWeight F w ∧ ∀ v : Fin n → 𝕂, (Fᴴ * F) *ᵥ v = v → ∑ i, v i = 0 → average F w *ᵥ v = v :=
  BalanceLaw.Proof.exists_closed_balance F hF hp hmax

example : type_of% @BalanceLaw.Release.exists_closed_balance.{u} = type_of% @BalanceLaw.exists_closed_balance.{u} := rfl

end BalanceLaw.Release
