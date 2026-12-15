import FramesCeiling.Statement

/-! Pinned statements for complex two-row Parseval frames: the exact values of M_C(2,n) for n = 2, 3, 4, 6, 12,
bounds for n = 8 and n = 11, and what equality forces for n = 6 and n = 12. -/
namespace TwoRow
namespace Statement
open Matrix FramesCeiling

/-- The squared norm of column `i`. -/
noncomputable def colEnergy {n : ℕ} (F : Matrix (Fin 2) (Fin n) ℂ) (i : Fin n) : ℝ := ‖F 0 i‖ ^ 2 + ‖F 1 i‖ ^ 2

/-- The number of columns `j` whose squared two-by-two determinant with column `i` equals `x`. -/
noncomputable def count {n : ℕ} (F : Matrix (Fin 2) (Fin n) ℂ) (i : Fin n) (x : ℝ) : ℕ :=
  (Finset.univ.filter (fun j => ‖F 0 i * F 1 j - F 1 i * F 0 j‖ ^ 2 = x)).card

def M_two : Prop := M ℂ 2 2 = 1
def M_three : Prop := M ℂ 2 3 = 1/3
def M_four : Prop := M ℂ 2 4 = 1/6
def M_six : Prop := M ℂ 2 6 = 1/18
def M_twelve : Prop := M ℂ 2 12 = (5 - Real.sqrt 5)/360

def six_pointwise : Prop :=
  ∀ F : Matrix (Fin 2) (Fin 6) ℂ, F * Fᴴ = 1 → minDet F (by decide) ≤ 1/18
def twelve_pointwise : Prop :=
  ∀ F : Matrix (Fin 2) (Fin 12) ℂ, F * Fᴴ = 1 → minDet F (by decide) ≤ (5 - Real.sqrt 5)/360
def six_attained : Prop :=
  ∃ F : Matrix (Fin 2) (Fin 6) ℂ, F * Fᴴ = 1 ∧ minDet F (by decide) = 1/18 ∧ ∀ i, colEnergy F i = 1/3
def twelve_attained : Prop :=
  ∃ F : Matrix (Fin 2) (Fin 12) ℂ, F * Fᴴ = 1 ∧ minDet F (by decide) = (5 - Real.sqrt 5)/360 ∧
    ∀ i, colEnergy F i = 1/6

def eight_lower : Prop := (4 - Real.sqrt 2)/112 ≤ M ℂ 2 8
def eight_upper : Prop := M ℂ 2 8 ≤ 137/5684
def eleven_lower : Prop := (5 - Real.sqrt 5)/300 ≤ M ℂ 2 11
def eleven_upper : Prop := M ℂ 2 11 ≤ 36/3685

/-- Every optimal 2 × 6 frame: each column has squared norm 1/3, and against each column exactly four columns give
squared determinant 1/18 and exactly one gives 1/9. -/
def six_counts : Prop :=
  ∀ F : Matrix (Fin 2) (Fin 6) ℂ, F * Fᴴ = 1 → 1/18 ≤ minDet F (by decide) →
    ∀ i, colEnergy F i = 1/3 ∧ count F i (1/18) = 4 ∧ count F i (1/9) = 1

/-- Every optimal 2 × 12 frame: each column has squared norm 1/6, and against each column exactly five columns give
squared determinant (5 − √5)/360, five give (5 + √5)/360 and one gives 1/36. -/
def twelve_counts : Prop :=
  ∀ F : Matrix (Fin 2) (Fin 12) ℂ, F * Fᴴ = 1 → (5 - Real.sqrt 5)/360 ≤ minDet F (by decide) →
    ∀ i, colEnergy F i = 1/6 ∧ count F i ((5 - Real.sqrt 5)/360) = 5 ∧
      count F i ((5 + Real.sqrt 5)/360) = 5 ∧ count F i (1/36) = 1

end Statement
end TwoRow
