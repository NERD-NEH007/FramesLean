import Eight.BoxTest

/-! Initial bounds, two-sided cost test and closed bisections. -/
namespace Eight.Checker
open Rebuild Masks

def initial (m : Mask) : Box := fun i j =>
  if i = j then ⟨0,0⟩ else if edge m i j then ⟨grid,grid⟩ else ⟨grid,9*grid⟩

def eight (f : Site → Nat) : Nat :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7))))))

def bound (b : Band → Nat) (B : Box) := eight fun i => eight fun j => b (B i j)
def cost (B : Box) : Bool := 260*grid ≤ 3*bound Band.lo B || bound Band.hi B ≤ 82*grid

def branch (B : Box) (a b : Site) (t : Nat) (left : Bool) : Box := fun i j =>
  let r := B i j
  if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then
    if left then ⟨r.lo,min r.hi t⟩ else ⟨max r.lo t,r.hi⟩
  else r

noncomputable section
variable {P : Model} {m : Mask} {B : Box}

theorem initial_ok (r : P.X.RowBounds) (p : P.realizes m) : Valid P (initial m) := by
  intro i j
  by_cases e : i = j
  · subst j
    simp [initial,Band.Has,P.self]
  by_cases f : edge m i j = true
  · simp [initial,Band.Has,e,f,(p i j).mp f]
  have ne := P.order.injective.ne e
  have l : 1 ≤ P.d i j := P.X.floor _ _ ne
  have u : P.d i j ≤ 9 := by
    unfold Model.d
    linarith only [P.X.single_excess ne,r.cap (P.order i)]
  simp only [initial,Band.Has,e,f,Bool.false_eq_true,if_false,Nat.cast_mul,Nat.cast_ofNat]
  constructor
  · simpa using mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) grid)
  rw [mul_comm (9:ℝ)]
  exact mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)

theorem eight_cast (f : Site → Nat) : (eight f:ℝ) = ∑ i, (f i:ℝ) := by
  simp only [eight,Nat.cast_add,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

theorem total (P : Model) : ∑ i, ∑ j, (grid:ℝ) * P.d i j = (grid:ℝ) * (2 * P.X.S) := by
  simp only [Model.d,← Finset.mul_sum,Equiv.sum_comp P.order,P.X.rows,P.X.total]

theorem cost_no (h : Valid P B) (k : cost B = true) : False := by
  have g : 0 < (grid:ℝ) := by norm_num [grid]
  simp only [cost,Bool.or_eq_true,decide_eq_true_eq] at k
  rcases k with k|k
  · have l : (bound Band.lo B : ℝ) ≤ (grid:ℝ)*(2*P.X.S) := by
      rw [← total P]
      simp only [bound,eight_cast]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (h i j).1
    have q : 260*(grid:ℝ) ≤ 3*(bound Band.lo B:ℝ) := by exact_mod_cast k
    linarith only [l,q,mul_lt_mul_of_pos_left P.X.upper g]
  have l : (grid:ℝ)*(2*P.X.S) ≤ (bound Band.hi B:ℝ) := by
    rw [← total P]
    simp only [bound,eight_cast]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (h i j).2
  have q : (bound Band.hi B:ℝ) ≤ 82*(grid:ℝ) := by exact_mod_cast k
  linarith only [l,q,mul_lt_mul_of_pos_left P.X.lower g]

theorem branch_ok (h : Valid P B) (a b : Site) (t : Nat) :
    Valid P (branch B a b t true) ∨ Valid P (branch B a b t false) := by
  have matchD {i j : Site} (e : i = a ∧ j = b ∨ i = b ∧ j = a) : P.d i j = P.d a b := by
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact P.symm _ _
  rcases le_total ((grid:ℝ)*P.d a b) t with q|q
  · left
    intro i j
    unfold branch
    dsimp only
    split
    · rename_i e
      simp only [Band.Has,if_true,Nat.cast_min]
      exact ⟨(h i j).1,le_min (h i j).2 (by rwa [matchD e])⟩
    exact h i j
  right
  intro i j
  unfold branch
  dsimp only
  split
  · rename_i e
    simp only [Band.Has,Bool.false_eq_true,if_false,Nat.cast_max]
    exact ⟨max_le (h i j).1 (by rwa [matchD e]),(h i j).2⟩
  exact h i j

end
end Eight.Checker
