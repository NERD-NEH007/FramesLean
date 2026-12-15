import Eight.GramBox

/-! The local test uses only the mixed height identity and the sign at an exposed triangle. -/
namespace Eight.Checker
open Rebuild Masks

abbrev Box := Site → Site → Band
def grid : Nat := 1048576
def Valid (P : Model) (B : Box) : Prop := ∀ i j, (B i j).Has (grid * P.d i j)

def cell (B : Box) (a b c x : Site) : Cell :=
  ⟨(B b c).mul (B x a),(B a c).mul (B x b),(B a b).mul (B x c)⟩

def term (B : Box) (a b c x y : Site) : Band :=
  ((((Band.mk 8 8).mul (B a b)).mul (B a c)).mul (B b c)).mul (B x y)

def face (m : Mask) (a b c x y : Site) : Bool :=
  edge m a b && edge m a c && edge m b c &&
    decide (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c)

def test (m : Mask) (B : Box) (a b c x y : Site) : Bool :=
  let u := cell B a b c x
  let v := cell B a b c y
  impossible (range u u) (range v v) ((range u v).less (term B a b c x y)) (face m a b c x y)

noncomputable section
variable {P : Model} {m : Mask} {B : Box}

def pt (P : Model) (a b c x : Site) : Point :=
  ⟨(grid * P.d b c)*(grid * P.d x a), (grid * P.d a c)*(grid * P.d x b),
    (grid * P.d a b)*(grid * P.d x c)⟩

def z (P : Model) (a b c x : Site) := (2*(grid:ℝ)^2)*P.height (a,b,c) x

theorem cell_ok (h : Valid P B) (a b c x : Site) :
    (cell B a b c x).Has (pt P a b c x) :=
  ⟨(h b c).mul (h x a),(h a c).mul (h x b),(h a b).mul (h x c)⟩

theorem scaled (P : Model) (a b c x y : Site) :
    z P a b c x * z P a b c y =
      4*bil (pt P a b c x) (pt P a b c y) -
        8*(grid * P.d a b)*(grid * P.d a c)*(grid * P.d b c)*(grid * P.d x y) := by
  have e := P.height_product (a,b,c) x y
  simp only [Model.form,Model.factor,gram4] at e
  unfold z bil pt
  linear_combination (4*(grid:ℝ)^4)*e

theorem self_ok (h : Valid P B) (a b c x : Site) :
    (range (cell B a b c x) (cell B a b c x)).Has (z P a b c x * z P a b c x) := by
  rw [scaled,P.self,mul_zero,mul_zero,sub_zero]
  exact range_ok (cell_ok h _ _ _ _) (cell_ok h _ _ _ _)

theorem test_no (h : Valid P B) (r : P.X.RowBounds) (p : P.realizes m)
    (a b c x y : Site) (k : test m B a b c x y = true) : False := by
  refine impossible_no (self_ok h a b c x) (self_ok h a b c y) ?_ ?_ k
  · rw [scaled]
    have u : (Band.mk 8 8).Has (8:ℝ) := by norm_num [Band.Has]
    exact (range_ok (cell_ok h _ _ _ _) (cell_ok h _ _ _ _)).less
      ((((u.mul (h a b)).mul (h a c)).mul (h b c)).mul (h x y))
  intro s
  simp only [face,Bool.and_eq_true,decide_eq_true_eq] at s
  obtain ⟨⟨⟨ab,ac⟩,bc⟩,xa,xb,xc,ya,yb,yc⟩ := s
  have ne {i j : Site} (e : i ≠ j) : P.order i ≠ P.order j := P.order.injective.ne e
  unfold z
  rw [mul_mul_mul_comm]
  have g : 0 < (grid:ℝ) := by norm_num [grid]
  refine mul_pos (by positivity) ?_
  exact r.same ((p _ _).mp ab) ((p _ _).mp ac) ((p _ _).mp bc)
    (ne xa) (ne xb) (ne xc) (ne ya) (ne yb) (ne yc)

end
end Eight.Checker
