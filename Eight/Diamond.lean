import Eight.ClusterTest
import Eight.HingeCut
import Eight.Restrictions

/-! A diamond with two adjacent degree-three vertices has a balanced pair
of rows and a useful projection formula. -/
namespace Eight.Stationary
noncomputable section
open Finset

structure Diamond (X : Stationary) (x y a b : Site) : Prop where
  xy : X.d x y = 1
  xa : X.d x a = 1
  xb : X.d x b = 1
  ya : X.d y a = 1
  yb : X.d y b = 1
  ab : a ≠ b
  onlyX : ∀ k, X.d x k = 1 → k = y ∨ k = a ∨ k = b
  onlyY : ∀ k, X.d y k = 1 → k = x ∨ k = a ∨ k = b

variable (X : Stationary)

def pairAxis (x y a b k : Site) :=
  2*(X.d k a + X.d k b) - X.d a b * (X.d k x + X.d k y)
def pairWing (x y a b k : Site) :=
  X.d a b * (X.d k x + X.d k y) + (2-X.d a b)*X.d k b - 2*X.d k a
def offset (x y k : Site) := X.d k x - X.d k y

namespace Diamond
variable {X} {x y a b : Site} (h : X.Diamond x y a b)
include h

theorem swap : X.Diamond y x a b :=
  ⟨(X.ds y x).trans h.xy,h.ya,h.yb,h.xa,h.xb,h.ab,h.onlyY,h.onlyX⟩

theorem reverse : X.Diamond x y b a := by
  refine ⟨h.xy,h.xb,h.xa,h.yb,h.ya,h.ab.symm,?_,?_⟩
  · intro k e; exact (h.onlyX k e).imp_right Or.symm
  · intro k e; exact (h.onlyY k e).imp_right Or.symm

theorem pairWing_eq (k : Site) :
    X.ht x y b a * X.ht x y b k = X.pairWing x y a b k := by
  rw [mixed_triangle h.xy h.xb h.yb,X.ds a x,X.ds a y,h.xa,h.ya,X.ds a k]
  unfold pairWing
  ring

theorem wing_pos (bounds : X.RowBounds) {k : Site}
    (kx : k ≠ x) (ky : k ≠ y) (kb : k ≠ b) : 0 < X.pairWing x y a b k := by
  rw [← h.pairWing_eq]
  exact bounds.same h.xy h.xb h.yb (X.distinct h.xa).symm (X.distinct h.ya).symm h.ab kx ky kb

theorem less_four (bounds : X.RowBounds) : 0 < 4-X.d a b := by
  have t := h.wing_pos bounds (X.distinct h.xa).symm (X.distinct h.ya).symm h.ab
  unfold pairWing at t
  rw [X.ds a x,X.ds a y,h.xa,h.ya,X.diag] at t
  by_contra! bad
  linarith only [t,mul_nonpos_of_nonneg_of_nonpos (X.pos_d h.ab).le bad]

theorem load_formula :
    X.r a + X.r b = 2*X.r y + (X.d a b-2)*X.r x + (4-X.d a b)*X.a x y := by
  have split (g : Site → ℝ) :
      (∑ j, X.a x j*g j) = X.a x y*g y + (X.a x a*g a + X.a x b*g b) := by
    rw [← sum_pair (f := fun j => X.a x j*g j) h.ab,← sum_insert (f := fun j => X.a x j*g j) (by
      simp [X.distinct h.ya,X.distinct h.yb] : y ∉ ({a,b} : Finset Site))]
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    have z : X.a x j = 0 := by
      by_contra ne
      exact hj (by simpa only [mem_insert,mem_singleton] using h.onlyX j (X.contact _ _ ne))
    rw [z,zero_mul]
  have t := split (fun _ => 1)
  simp only [mul_one,X.load] at t
  have u := X.column_field a x
  have v := X.column_field b x
  have w := X.column_field y x
  dsimp only at u v w
  simp only [split,X.diag,X.ds b a,X.ds b y,X.ds a y,h.xa,h.xb,h.ya,h.yb,h.xy] at u v w
  linarith only [t,u,v,w,congrArg (fun c => X.d a b*c) t]

theorem equal_rows (bounds : X.RowBounds) : X.r x = X.r y := by
  have e := h.swap.load_formula
  rw [X.symm y x] at e
  apply mul_left_cancel₀ (h.less_four bounds).ne'
  linarith only [e,h.load_formula]

theorem sum_pos (test : X.ClusterTest) (bounds : X.RowBounds) :
    0 < 2*(X.r a + X.r b) - X.d a b*(X.r x+X.r y) := by
  have e := test {x,y} a b h.ab (by
    intro i hi k hk ik
    simp only [mem_insert,mem_singleton] at hi
    simp only [mem_compl,mem_insert,mem_singleton,not_or] at hk
    rcases hi with rfl|rfl
    · exact (h.onlyX k ik).resolve_left hk.2
    · exact (h.onlyY k ik).resolve_left hk.1)
  have step (k : Site) :
      (∑ i ∈ ({x,y} : Finset Site),
        (X.d i b*X.d a k + X.d i a*X.d b k-X.d a b*X.d i k)) = X.pairAxis x y a b k := by
    rw [sum_pair (X.distinct h.xy),h.xa,h.xb,h.ya,h.yb,X.ds a k,X.ds b k,X.ds x k,X.ds y k]
    unfold pairAxis
    ring
  simp only [step] at e
  have col (k) : ∑ j, X.d j k = X.r k := by simp only [X.ds _ k,X.rows]
  have q := sum_add_sum_compl {x,y} (X.pairAxis x y a b)
  have total : (∑ k, X.pairAxis x y a b k) = 2*(X.r a + X.r b) - X.d a b*(X.r x+X.r y) := by
    simp only [pairAxis,sum_sub_distrib,← mul_sum,sum_add_distrib,col]
  rw [total,sum_pair (X.distinct h.xy)] at q
  have p : X.pairAxis x y a b x + X.pairAxis x y a b y = 2*(4-X.d a b) := by
    simp only [pairAxis,h.xa,h.xb,h.ya,h.yb,X.diag,X.ds y x,h.xy]
    ring
  linarith only [p,e,q,h.less_four bounds]

end Diamond
end
end Eight.Stationary
