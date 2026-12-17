import Antiprism8.Proof
import Antiprism8.Phase

/-! Released statements of Antiprism8, each tied to its pinned `Statement` by `rfl`. -/
namespace Antiprism8.Release
open FramesCeiling Matrix

theorem antiprism_frame :
    Antiprism8.frame * Antiprism8.frameᴴ = 1 ∧
      ∀ c : Fin 2 ↪o Fin 8, (4 - Real.sqrt 2) / 112 ≤ ‖(Antiprism8.frame.submatrix id c).det‖ ^ 2 :=
  Antiprism8.antiprism_frame

theorem eight_lower : (4 - Real.sqrt 2) / 112 ≤ M ℂ 2 8 := Antiprism8.eight_lower

example : type_of% antiprism_frame = Antiprism8.Statement.antiprism_frame := rfl
example : type_of% eight_lower = Antiprism8.Statement.eight_lower := rfl

end Antiprism8.Release
