import Eight.TwoContacts
import Eight.HeightSign

/-! Project onto the span of a site and its two neighbors.
The opposite edge need not be a contact. -/
namespace Eight.Stationary
noncomputable section
open Finset

variable (X : Stationary)

def axis (i a b x : Site) := X.d x a + X.d x b - X.d a b * X.d x i
def wing (i a b x : Site) := X.d x b - X.d x a + X.d a b * X.d x i

namespace TwoContacts
variable {X} {i a b : Site} (h : X.TwoContacts i a b)
include h

theorem mixed_hinge (x y : Site) :
    X.ht i a b x * X.ht i a b y =
    X.d a b * X.axis i a b x * X.d y i + X.wing i a b x * X.d y a +
    X.wing i b a x * X.d y b - 2*X.d a b*X.d x y := by
  have e := mixed (X.p i) (X.p a) (X.p b) (X.p x) (X.p i) (X.p a) (X.p b) (X.p y)
  have op (u v : V) : B u v = D u v / 2 := by unfold D; ring
  simp only [op,X.coords,X.diag,X.ds a i,X.ds b i,X.ds b a,X.ds i y,X.ds a y,X.ds b y,
    h.ia,h.ib] at e
  unfold gram4 at e
  unfold ht heightAt axis wing
  rw [X.ds b a]
  linear_combination 16*e

theorem zero_base : X.ht i a b i = 0 ∧ X.ht i a b a = 0 ∧ X.ht i a b b = 0 := by
  have e (x) := h.mixed_hinge x x
  have u := e i
  have v := e a
  have w := e b
  simp only [axis,wing,X.diag,X.ds a i,X.ds b i,X.ds b a,h.ia,h.ib] at u v w
  exact ⟨by nlinarith only [u],by nlinarith only [v],by nlinarith only [w]⟩

theorem row_project (x : Site) :
    X.d a b * X.axis i a b x * X.r i + X.wing i a b x * X.r a +
    X.wing i b a x * X.r b = 2*X.d a b*X.r x := by
  rw [← h.row x,h.poles.1,h.poles.2,← h.load]
  unfold axis wing
  rw [X.ds b a]
  ring

theorem axis_field : X.FieldEq (X.axis i a b) (2*X.delta i) := by
  rw [← h.identity]
  exact ((X.column_field a).add (X.column_field b)).sub ((X.column_field i).scale (X.d a b))

theorem signed_field (w : Site) :
    X.FieldEq (fun x => X.ht i a b w * X.ht i a b x) 0 := by
  have e := ((((X.column_field i).scale (X.d a b * X.axis i a b w)).add
    ((X.column_field a).scale (X.wing i a b w))).add
    ((X.column_field b).scale (X.wing i b a w))).sub ((X.column_field w).scale (2*X.d a b))
  rw [h.row_project w,sub_self] at e
  have same : (fun x => X.ht i a b w * X.ht i a b x) =
      (fun x => X.d a b * X.axis i a b w * X.d x i + X.wing i a b w * X.d x a +
        X.wing i b a w * X.d x b - 2*X.d a b*X.d x w) := by
    funext x
    rw [h.mixed_hinge,X.ds w x]
  rw [same]
  exact e

theorem wings (bounds : X.RowBounds) {x : Site} (xi : x ≠ i) (xa : x ≠ a) (xb : x ≠ b) :
    0 < X.wing i a b x ∧ 0 < X.wing i b a x := by
  have l := bounds.edge_gap h.ia xi.symm xa.symm
  have r := bounds.edge_gap h.ib xi.symm xb.symm
  rw [X.ds a x,X.ds i x,← h.row x,h.poles.1,← h.load] at l
  rw [X.ds b x,X.ds i x,← h.row x,h.poles.2,← h.load] at r
  have p : 0 < X.a i a * X.wing i a b x := by unfold wing; linarith only [r]
  have q : 0 < X.a i b * X.wing i b a x := by unfold wing; rw [X.ds b a]; linarith only [l]
  exact ⟨pos_of_mul_pos_right p (X.nn _ _),pos_of_mul_pos_right q (X.nn _ _)⟩

theorem flat_negative (bounds : X.RowBounds) {x : Site} (xi : x ≠ i) (xa : x ≠ a)
    (xb : x ≠ b) (flat : X.ht i a b x = 0) : X.axis i a b x < 0 := by
  have e := h.mixed_hinge x x
  rw [flat,X.diag] at e
  obtain ⟨l,r⟩ := h.wings bounds xi xa xb
  have p (u v : Site) (uv : u ≠ v) : 0 < X.d u v := by linarith only [X.floor u v uv]
  by_contra! hn
  linarith only [e,mul_pos l (p x a xa),mul_pos r (p x b xb),
    mul_nonneg (mul_nonneg (p a b h.ab).le hn) (p x i xi).le]

theorem nonflat (bounds : X.RowBounds) (hd : 1 ≤ X.delta i) :
    ∃ w, X.ht i a b w ≠ 0 := by
  by_contra! flat
  have neg (x : Site) (xi : x ≠ i) : X.axis i a b x ≤ 0 := by
    by_cases xa : x = a
    · subst x; simp [axis,X.diag,X.ds a i,h.ia]
    by_cases xb : x = b
    · subst x; simp [axis,X.diag,X.ds b i,h.ib,X.ds b a]
    exact (h.flat_negative bounds xi xa xb (flat x)).le
  have hc : ({i,a,b} : Finset Site).card = 3 :=
    card_eq_three.mpr ⟨i,a,b,X.distinct h.ia,X.distinct h.ib,h.ab,rfl⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ({i,a,b} : Finset Site)ᶜ.card by
    rw [card_compl,hc]; decide)
  simp only [mem_compl,mem_insert,mem_singleton,not_or] at hx
  have lt : (∑ x ∈ univ.erase i, X.axis i a b x) < 0 :=
    sum_neg' (fun x hx => neg _ (mem_erase.mp hx).1)
      ⟨x,mem_erase.mpr ⟨hx.1,mem_univ _⟩,h.flat_negative bounds hx.1 hx.2.1 hx.2.2 (flat x)⟩
  have col (k) : ∑ y, X.d y k = X.r k := by simp only [X.ds _ k,X.rows]
  have total : (∑ x, X.axis i a b x) = 2*X.delta i := by
    simp only [axis,sum_sub_distrib,sum_add_distrib,← mul_sum,col,h.identity]
  rw [← add_sum_erase _ _ (mem_univ i)] at total
  have ai : X.axis i a b i = 2 := by simp [axis,h.ia,h.ib,X.diag]; norm_num
  linarith only [total,ai,lt,hd]

end TwoContacts
end
end Eight.Stationary
