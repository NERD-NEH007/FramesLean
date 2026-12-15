import Eight.StressDual

/-! Integer endpoint tests for forcing one specified positive multiplier. -/
namespace Eight.StressDual
open Rebuild Finset

def bot (k : Site) : ℤ := ![0,100,100,220,180,220,100,100] k
def top (k : Site) : ℤ := ![0,120,120,262,220,262,120,120] k

def Box (P : Model) : Prop := ∀ i j, (bot (j-i):ℝ) ≤ 100 * P.d i j ∧
    100 * P.d i j ≤ (top (j-i):ℝ)

def total (g : Site → ℤ) :=
  g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + g 7))))))

def lower (p : Test) (i : Site) := total fun k =>
  p i k * (if 0 ≤ p i k then bot (k-i) else top (k-i))

def upper (p : Test) (i j : Site) := total fun k =>
  p i k * (if k = i then 100 else if 0 ≤ p i k then top (k-j) else bot (k-j))

def check (p : Test) (d : Site) : Bool :=
  decide (∀ i, 0 < total (fun k => p k i) ∧ 0 ≤ lower p i ∧
    ∀ j, i ≠ j → bot (j-i) ≤ 100 → ¬ (i = 0 ∧ j = d) → ¬ (i = d ∧ j = 0) →
      upper p i j + upper p j i ≤ 0)

theorem total_cast (g : Site → ℤ) : (total g:ℝ) = ∑ k, (g k:ℝ) := by
  simp only [total,Int.cast_add,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

theorem row_floor : ∀ i : Site, 1000 ≤ total (fun k => bot (k-i)) := by decide +kernel

noncomputable section
variable {P : Model} (h : Box P)
include h

theorem min_row (x : Site) : 10 ≤ P.X.r x := by
  obtain ⟨i,rfl⟩ := P.order.surjective x
  have a : (1000:ℝ) ≤ (total (fun k => bot (k-i)):ℝ) := by exact_mod_cast row_floor i
  rw [total_cast] at a
  have b := a.trans (sum_le_sum (s := univ) fun k _ => (h i k).1)
  simp only [Model.d,← mul_sum,Equiv.sum_comp P.order,P.X.rows] at b
  linarith only [b]

theorem lower_ok (p : Test) (i : Site) : (lower p i : ℝ) ≤ K P p i i := by
  rw [lower,total_cast,K]
  apply sum_le_sum
  intro k _
  rw [Int.cast_mul]
  split
  · rename_i g
    exact mul_le_mul_of_nonneg_left (h i k).1 (by exact_mod_cast g)
  rename_i g
  exact mul_le_mul_of_nonpos_left (h i k).2 (by exact_mod_cast (le_of_not_ge g))

theorem upper_ok (p : Test) (i j : Site) (e : P.d i j = 1) : K P p i j ≤ (upper p i j:ℝ) := by
  rw [upper,total_cast,K]
  apply sum_le_sum
  intro k _
  rw [Int.cast_mul]
  split
  · rename_i f
    subst k
    rw [P.symm j i,e]
    norm_num
  split
  · rename_i g
    exact mul_le_mul_of_nonneg_left (h j k).2 (by exact_mod_cast g)
  rename_i g
  exact mul_le_mul_of_nonpos_left (h j k).1 (by exact_mod_cast (le_of_not_ge g))

theorem force (p : Test) (d : Site) (pass : check p d = true) :
    0 < P.X.a (P.order 0) (P.order d) := by
  have ok := of_decide_eq_true pass
  apply lt_of_le_of_ne (P.X.nn _ _)
  intro miss
  apply dual P p (fun i => negative P.X (min_row h) _)
  · intro k
    rw [← total_cast (fun i => p i k)]
    exact_mod_cast (ok k).1
  · intro i
    exact le_trans (by exact_mod_cast (ok i).2.1 : (0:ℝ) ≤ (lower p i:ℝ)) (lower_ok h p i)
  intro i j active
  have e : P.d i j = 1 := P.X.contact _ _ active
  have ne : i ≠ j := by
    rintro rfl
    rw [P.self] at e
    norm_num at e
  have l : bot (j-i) ≤ 100 := by
    have z := (h i j).1
    rw [e,mul_one] at z
    exact_mod_cast z
  have u := (ok i).2.2 j ne l (by
    rintro ⟨rfl,rfl⟩
    exact active miss.symm) (by
    rintro ⟨rfl,rfl⟩
    exact active ((P.X.symm _ _).trans miss.symm))
  refine (add_le_add (upper_ok h p i j e) (upper_ok h p j i ((P.symm _ _).trans e))).trans ?_
  exact_mod_cast u

end
end Eight.StressDual
