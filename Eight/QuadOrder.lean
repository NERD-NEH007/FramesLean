import Eight.QuadPath

/-! Recording sign agreement on unordered four-element sets. -/
namespace Eight.Quad
noncomputable section
open Rebuild Masks

def det (P : Model) (t : Step) :=
  vol (pt P t.1) (pt P t.2.1) (pt P t.2.2.1) (pt P t.2.2.2)

def Same (P Q : Model) (t : Step) : Prop := 0 < det P t * det Q t

variable {P Q : Model} {m : Mask} {x y a b c d : Site}

theorem swap₁ (x y a b : V) : vol y x a b = -vol x y a b := by
  simp [vol,expand4,gram4]
  ring

theorem swap₂ (x y a b : V) : vol x a y b = -vol x y a b := by
  simp [vol,expand4,gram4]
  ring

theorem swap₃ (x y a b : V) : vol x y b a = -vol x y a b := by
  simp [vol,expand4,gram4]
  ring

theorem same₁ : Same P Q (y,x,a,b) ↔ Same P Q (x,y,a,b) := by
  simp only [Same,det,swap₁ (pt P x) (pt P y),swap₁ (pt Q x) (pt Q y),neg_mul_neg]

theorem same₂ : Same P Q (x,a,y,b) ↔ Same P Q (x,y,a,b) := by
  simp only [Same,det,swap₂ (pt P x) (pt P y) (pt P a),swap₂ (pt Q x) (pt Q y) (pt Q a),
    neg_mul_neg]

theorem same₃ : Same P Q (x,y,b,a) ↔ Same P Q (x,y,a,b) := by
  simp only [Same,det,swap₃ (pt P x) (pt P y) (pt P a) (pt P b),
    swap₃ (pt Q x) (pt Q y) (pt Q a) (pt Q b),neg_mul_neg]

theorem height_det (P : Model) (t : Step) : P.height t.2 t.1 = -4 * det P t := by
  obtain ⟨i,j,k,l⟩ := t
  change 4 * vol (pt P j) (pt P k) (pt P l) (pt P i) =
    -4 * vol (pt P i) (pt P j) (pt P k) (pt P l)
  rw [swap₃ (pt P j) (pt P k) (pt P i),swap₂ (pt P j) (pt P i),swap₁ (pt P i)]
  ring

theorem Drawing.star_ne (h : Drawing P m) {t : Step} (st : StarAt m t) : det P t ≠ 0 := by
  intro z
  apply st.nz h.read h.screen
  rw [height_det,z,mul_zero]

theorem compare {a b : ℝ} (na : a ≠ 0) (nb : b ≠ 0) :
    0 < a * b ↔ (0 < a ↔ 0 < b) := by
  rw [mul_pos_iff]
  rcases na.lt_or_gt with g|g <;> rcases nb.lt_or_gt with h|h <;>
    simp [g,h,not_lt.mpr g.le,not_lt.mpr h.le]

theorem Drawing.faces (h : Drawing P m) (xy : edge m x y = true) (xa : edge m x a = true)
    (ya : edge m y a = true) (cx : c ≠ x) (cy : c ≠ y) (ca : c ≠ a)
    (dx : d ≠ x) (dy : d ≠ y) (da : d ≠ a) :
    0 < det P (x,y,a,c) * det P (x,y,a,d) := by
  have t := h.screen.bounds.same ((h.read _ _).mp xy) ((h.read _ _).mp xa)
    ((h.read _ _).mp ya) (P.order.injective.ne cx) (P.order.injective.ne cy)
    (P.order.injective.ne ca) (P.order.injective.ne dx) (P.order.injective.ne dy)
    (P.order.injective.ne da)
  unfold det pt
  unfold Stationary.ht heightAt at t
  rw [mul_mul_mul_comm] at t
  exact (mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 4 * 4)).mp t

theorem Drawing.quads (h : Drawing P m) {e : Site}
    (xy : edge m x y = true) (ab : edge m a b = true)
    (xa : edge m x a = true) (yb : edge m y b = true) (xb : x ≠ b) (ya : y ≠ a)
    (u : Off x y a b c) (v : Off x y a b d)
    (xc : edge m x c = true) (yd : edge m y d = true)
    (path : edge m c d = true ∨ (Off x y a b e ∧ edge m c e = true ∧ edge m e d = true)) :
    0 < det P (x,y,a,c) * det P (x,y,b,d) := by
  have f : StarAt m (x,y,a,c) := ⟨⟨ya,u.2.1.symm,u.2.2.1.symm⟩,xy,xa,xc⟩
  have g : StarAt m (y,x,b,d) := ⟨⟨xb,v.1.symm,v.2.2.2.symm⟩,
    (h.read _ _).mpr ((P.symm _ _).trans ((h.read _ _).mp xy)),yb,yd⟩
  have z : det P (x,y,b,d) ≠ 0 := by
    have t := h.star_ne g
    simp only [det,swap₁ (pt P x) (pt P y),neg_ne_zero] at t
    exact t
  exact (compare (h.star_ne f) z).mpr (quadrilateral h xy ab xa yb xb ya u v xc yd path)

theorem transfer {i j : Step} (p : 0 < det P i * det P j) (q : 0 < det Q i * det Q j) :
    Same P Q i → Same P Q j := by
  intro h
  have t := mul_pos p q
  rw [mul_mul_mul_comm] at t
  exact (mul_pos_iff_of_pos_left h).mp t

end
end Eight.Quad
