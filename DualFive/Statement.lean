import FramesCeiling.Statement

namespace DualFive
open Matrix FramesCeiling

namespace Statement

def attainment : Prop := ∃ F : Matrix (Fin 3) (Fin 5) ℂ, F * Fᴴ = 1 ∧ minDet F (by decide) = (1 : ℝ)/12
def pointwise : Prop := ∀ F : Matrix (Fin 3) (Fin 5) ℂ, F * Fᴴ = 1 → minDet F (by decide) ≤ (1 : ℝ)/12
def upper : Prop := ∀ {t : ℝ}, FeasibleFloor ℂ 3 5 t → t ≤ 1/12
def attained_floor : Prop := FeasibleFloor ℂ 3 5 (1/12)
def nonempty : Prop := (floors ℂ 3 5).Nonempty
def bddAbove : Prop := BddAbove (floors ℂ 3 5)
def exact_value : Prop := M ℂ 3 5 = (1 : ℝ)/12

end Statement
end DualFive
