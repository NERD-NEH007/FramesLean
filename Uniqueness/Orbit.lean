import FramesTau.Spectral
import Mathlib.LinearAlgebra.UnitaryGroup

namespace Uniqueness
open Matrix Frames36 FramesTau
abbrev Frame := Matrix (Fin 3) (Fin 6) ℂ

/-- One row unitary, one permutation, and an independent phase for each output column. -/
def TwoMUB (F : Frame) : Prop :=
  ∃ U : Matrix.unitaryGroup (Fin 3) ℂ, ∃ σ : Equiv.Perm (Fin 6), ∃ z : Fin 6 → ℂ,
    (∀ j, Complex.normSq (z j) = 1) ∧
    ∀ i j, F i j = ((U : Matrix (Fin 3) (Fin 3) ℂ) * F0) i (σ j) * z j

def TauFloor (F : Frame) : Prop :=
  ∀ t ∈ triples, ∀ v, tstar * nsq v ≤ qf F t.1 t.2.1 t.2.2 v

theorem witness_in_orbit : TwoMUB F0 := by
  refine ⟨1, Equiv.refl _, fun _ => 1, by simp, ?_⟩
  intro i j
  simp
end Uniqueness
