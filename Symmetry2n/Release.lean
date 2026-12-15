import Symmetry2n.Statement
import Symmetry2n.Main
import Symmetry2n.Existence

/-! Theorem A in the form of the pinned statements of `Symmetry2n/Statement.lean`. -/
namespace Symmetry2n.Release
open Matrix

theorem theoremA_groupBound :
    ∀ n : ℕ, 3 ≤ n → ∀ F : Matrix (Fin 2) (Fin n) ℂ, Symmetry2n.IsMaximizer F →
      (Symmetry2n.symmetrySet F).encard ≤ 120 :=
  _root_.Symmetry2n.theoremA_groupBound

theorem theoremA_noLargeRotation :
    ∀ n : ℕ, 3 ≤ n → ∀ F : Matrix (Fin 2) (Fin n) ℂ, Symmetry2n.IsMaximizer F →
      ∀ A ∈ Symmetry2n.symmetrySet F, (A : Matrix (Fin 3) (Fin 3) ℝ).det = 1 →
        0 < orderOf A ∧ orderOf A < 12 :=
  _root_.Symmetry2n.theoremA_noLargeRotation

theorem theoremA_orbitBound :
    ∀ n : ℕ, 3 ≤ n → ∀ F : Matrix (Fin 2) (Fin n) ℂ, Symmetry2n.IsMaximizer F →
      ⌈(n : ℝ) / 120⌉₊ ≤ (Symmetry2n.siteOrbits F).ncard ∧ (Symmetry2n.siteOrbits F).ncard ≤ n :=
  _root_.Symmetry2n.theoremA_orbitBound

theorem maximizerExists :
    ∀ n : ℕ, 2 ≤ n → ∃ F : Matrix (Fin 2) (Fin n) ℂ, Symmetry2n.IsMaximizer F :=
  _root_.Symmetry2n.maximizerExists

example : (type_of% @Symmetry2n.Release.theoremA_groupBound) = Symmetry2n.TheoremA_GroupBound := rfl
example : (type_of% @Symmetry2n.Release.theoremA_noLargeRotation) = Symmetry2n.TheoremA_NoLargeRotation := rfl
example : (type_of% @Symmetry2n.Release.theoremA_orbitBound) = Symmetry2n.TheoremA_OrbitBound := rfl
example : (type_of% @Symmetry2n.Release.maximizerExists) = Symmetry2n.MaximizerExists := rfl

end Symmetry2n.Release
