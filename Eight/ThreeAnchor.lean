import Eight.TripleTable

/-! Mixed heights for arbitrary anchor triples. The anchors need not be contacts. -/
namespace Eight.Rebuild
noncomputable section
open Stationary

abbrev Anchors := Site × Site × Site
abbrev Step := Site × Anchors

def sep (A : Anchors) : Prop := A.1 ≠ A.2.1 ∧ A.1 ≠ A.2.2 ∧ A.2.1 ≠ A.2.2
def seen (L : List Site) (A : Anchors) : Prop :=
  A.1 ∈ L ∧ A.2.1 ∈ L ∧ A.2.2 ∈ L

structure Model where
  X : Stationary
  order : Equiv.Perm Site

namespace Model
variable (P : Model)
def d (x y : Site) := P.X.d (P.order x) (P.order y)
def height (A : Anchors) (x : Site) :=
  P.X.ht (P.order A.1) (P.order A.2.1) (P.order A.2.2) (P.order x)
def factor (A : Anchors) := 2*P.d A.1 A.2.1 * P.d A.1 A.2.2 * P.d A.2.1 A.2.2
def form (A : Anchors) (x y : Site) := -gram4
    0 (P.d A.1 A.2.1) (P.d A.1 A.2.2) (P.d y A.1)
    (P.d A.1 A.2.1) 0 (P.d A.2.1 A.2.2) (P.d y A.2.1)
    (P.d A.1 A.2.2) (P.d A.2.1 A.2.2) 0 (P.d y A.2.2)
    (P.d x A.1) (P.d x A.2.1) (P.d x A.2.2) 0

theorem self (i : Site) : P.d i i = 0 := P.X.diag _
theorem symm (i j : Site) : P.d i j = P.d j i := P.X.ds _ _
theorem positive (i j : Site) (n : i ≠ j) : 0 < P.d i j := P.X.pos_d (P.order.injective.ne n)

theorem height_product (A : Anchors) (x y : Site) :
    P.height A x * P.height A y = P.form A x y - P.factor A * P.d x y := by
  let v := fun i => P.X.p (P.order i)
  have e (i j) : B (v i) (v j) = P.d i j/2 := by
    have t : D (v i) (v j) = P.d i j := P.X.coords _ _
    unfold D at t
    linarith only [t]
  obtain ⟨a,b,c⟩ := A
  have t := mixed (v a) (v b) (v c) (v x) (v a) (v b) (v c) (v y)
  simp only [e,P.self,P.symm b a,P.symm c a,P.symm c b,P.symm a y,P.symm b y,P.symm c y] at t
  change (4*vol (v a) (v b) (v c) (v x))*(4*vol (v a) (v b) (v c) (v y)) = _
  simp only [form,factor]
  unfold gram4 at *
  linear_combination 16*t

/-- A five-index relation on squared readings. -/
theorem five (A : Anchors) (x y : Site) :
    (P.form A x y - P.factor A * P.d x y)^2 = P.form A x x * P.form A y y := by
  have t (i) : P.height A i * P.height A i = P.form A i i := by
    rw [height_product,P.self,mul_zero,sub_zero]
  rw [← P.height_product,← t,← t]
  ring

theorem factor_pos {A : Anchors} (s : sep A) : 0 < P.factor A :=
  mul_pos (mul_pos (mul_pos (by norm_num) (P.positive _ _ s.1)) (P.positive _ _ s.2.1))
    (P.positive _ _ s.2.2)

end Model
end
end Eight.Rebuild
