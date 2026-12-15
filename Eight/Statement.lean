import FramesCeiling.Statement

/-! Pinned statements for complex two-row Parseval frames with eight columns: the bounds
(4 − √2)/112 ≤ M_C(2,8) < 753/31250, the largest floor among frames with the contact pattern of an antiprism, the
reduction of the sharp value to that pattern, and the attainment of M_C(d,n) by some Parseval frame. -/
namespace Eight
namespace Statement
open Matrix FramesCeiling

/-- The squared two-by-two determinant of columns `i` and `j`. -/
noncomputable def minor (F : Matrix (Fin 2) (Fin 8) ℂ) (i j : Fin 8) : ℝ :=
  ‖F 0 i * F 1 j - F 1 i * F 0 j‖ ^ 2

/-- `m` is a common lower bound of all squared two-by-two minors of `F`. -/
def Floor (F : Matrix (Fin 2) (Fin 8) ℂ) (m : ℝ) : Prop :=
  ∀ c : Fin 2 ↪o Fin 8, m ≤ ‖(F.submatrix id c).det‖ ^ 2

/-- The contact pattern: for some ordering `σ` of the eight columns, the minors of consecutive columns and of columns
two apart (indices mod 8) all equal `m`, so the pairs at `m` contain the square of an eight-cycle. -/
def Pattern (F : Matrix (Fin 2) (Fin 8) ℂ) (m : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 8), ∀ i, minor F (σ i) (σ (i + 1)) = m ∧ minor F (σ i) (σ (i + 2)) = m

/-- The floors of Parseval frames with the contact pattern at their floor. -/
def contactFloors : Set ℝ :=
  {m | ∃ F : Matrix (Fin 2) (Fin 8) ℂ, F * Fᴴ = 1 ∧ Floor F m ∧ Pattern F m}

/-- Some optimal frame has the contact pattern at the optimum. -/
def HasPatternOptimizer : Prop :=
  ∃ F : Matrix (Fin 2) (Fin 8) ℂ, F * Fᴴ = 1 ∧ minDet F (by decide) = M ℂ 2 8 ∧ Pattern F (M ℂ 2 8)

def global_bounds : Prop := (4 - Real.sqrt 2)/112 ≤ M ℂ 2 8 ∧ M ℂ 2 8 < 753/31250
def strict_improvement : Prop := (753 : ℝ)/31250 < 137/5684
def contact_maximum : Prop := IsGreatest contactFloors ((4 - Real.sqrt 2)/112)
def global_iff : Prop := M ℂ 2 8 = (4 - Real.sqrt 2)/112 ↔ HasPatternOptimizer
def reduction : Prop :=
  (4 - Real.sqrt 2)/112 < M ℂ 2 8 →
    ∃ F : Matrix (Fin 2) (Fin 8) ℂ, F * Fᴴ = 1 ∧ minDet F (by decide) = M ℂ 2 8 ∧
      (4 - Real.sqrt 2)/112 < minDet F (by decide) ∧ minDet F (by decide) < 753/31250 ∧
      ¬ Pattern F (minDet F (by decide))
def M_attained : Prop :=
  ∀ d n : ℕ, ∀ hd : d ≤ n, ∃ G : Matrix (Fin d) (Fin n) ℂ, G * Gᴴ = 1 ∧ minDet G hd = M ℂ d n

end Statement
end Eight
