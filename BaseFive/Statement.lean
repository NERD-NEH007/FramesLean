import FramesCeiling.Statement
import Frames36.Statement

namespace BaseFive
open Matrix FramesCeiling

abbrev Frame := Matrix (Fin 2) (Fin 5) ℂ
noncomputable def W : Frame := Frames36.F0.submatrix Fin.succ Fin.succ

namespace Statement

def min_le : Prop := ∀ (F : Frame) (c : Fin 2 ↪o Fin 5), minDet F (by decide) ≤ ‖(F.submatrix id c).det‖ ^ 2
def attainment : Prop := W * Wᴴ = 1 ∧ minDet W (by decide) = (1 : ℝ)/12
def pointwise : Prop := ∀ F : Frame, F * Fᴴ = 1 → minDet F (by decide) ≤ (1 : ℝ)/12
def feasible_upper : Prop := ∀ {t : ℝ}, FeasibleFloor ℂ 2 5 t → t ≤ 1/12
def attained_floor : Prop := (1 : ℝ)/12 ∈ floors ℂ 2 5
def nonempty : Prop := (floors ℂ 2 5).Nonempty
def bddAbove : Prop := BddAbove (floors ℂ 2 5)
def exact_value : Prop := M ℂ 2 5 = (1 : ℝ)/12

end Statement
end BaseFive
