import Eight.CapRows

/-! Adjacent contact triangles remove a first reflection ambiguity. -/
namespace Eight.Quad
noncomputable section
open Rebuild Masks

variable {P Q : Model} {m : Mask} {a b c d x : Site}

def Hinge (m : Mask) (a b c d x : Site) : Prop :=
  edge m a b = true ∧ edge m a c = true ∧ edge m b c = true ∧
  edge m x a = true ∧ edge m x b = true ∧ edge m x d = true ∧
  d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ x ≠ c

instance (m : Mask) (a b c d x : Site) : Decidable (Hinge m a b c d x) := by
  unfold Hinge
  infer_instance

theorem Drawing.rev (p : Drawing P m) (ax : edge m a x = true) : edge m x a = true :=
  (p.read _ _).mpr ((P.symm _ _).trans ((p.read _ _).mp ax))

theorem Drawing.opposite (p : Drawing P m) (h : Hinge m a b c d x) :
    P.height (a,b,d) x * P.height (a,b,d) c < 0 := by
  obtain ⟨ab,ac,bc,xa,xb,xd,da,db,dc,xc⟩ := h
  have f := p.faces ab ac bc (p.ne xa) (p.ne xb) xc da db dc
  have g := p.faces ab (p.rev xa) (p.rev xb) (p.ne ac).symm (p.ne bc).symm xc.symm
    da db (p.ne xd).symm
  have flip (i j) : det P (a,b,j,i) = -det P (a,b,i,j) := swap₃ _ _ _ _
  rw [flip c x] at g
  have z : det P (a,b,x,d) * det P (a,b,c,d) < 0 := by
    rcases mul_pos_iff.mp f with t|t <;> rcases mul_pos_iff.mp g with u|u
    · linarith only [t.1,u.1]
    · exact mul_neg_of_neg_of_pos u.2 t.2
    · exact mul_neg_of_pos_of_neg u.2 t.2
    · linarith only [t.1,u.1]
  change 4 * det P (a,b,d,x) * (4 * det P (a,b,d,c)) < 0
  rw [flip x d,flip c d]
  linarith only [z]

theorem hinge_entry (p : Drawing P m) (q : Drawing Q m) (h : Hinge m a b c d x)
    (e : Agree P Q [a,b,c,d]) : P.d x c = Q.d x c := by
  have hp := p.opposite h
  have hq := q.opposite h
  obtain ⟨ab,_,_,xa,xb,xd,da,db,_⟩ := h
  have s : seen [a,b,c,d] (a,b,d) := by simp [seen]
  have k : sep (a,b,d) := ⟨p.ne ab,da.symm,db.symm⟩
  have same (y) (mxy : edge m x y = true) : P.d x y = Q.d x y :=
    ((p.read _ _).mp mxy).trans ((q.read _ _).mp mxy).symm
  have mat : Match P Q (a,b,d) x := ⟨same _ xa,same _ xb,same _ xd⟩
  have t : Match P Q (a,b,d) c := e.matches s (by simp)
  have sq : (P.height (a,b,d) x * P.height (a,b,d) c)^2 =
      (Q.height (a,b,d) x * Q.height (a,b,d) c)^2 := by
    rw [mul_pow,mul_pow,P.sq_height,P.sq_height,Q.sq_height,Q.sq_height,
      e.project s mat mat,e.project s t t]
  have prod := (sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_right (by intro bad; linarith only [hp,hq,bad])
  rw [P.height_product,Q.height_product,e.project s mat t,e.factor s] at prod
  exact mul_left_cancel₀ (Q.factor_pos k).ne' (by linarith only [prod])

theorem hinge_agree (p : Drawing P m) (q : Drawing Q m) (h : Hinge m a b c d x)
    (e : Agree P Q [a,b,c,d]) : Agree P Q [x,a,b,c,d] := by
  have hc := hinge_entry p q h e
  obtain ⟨_,_,_,xa,xb,xd,_⟩ := h
  have same (y) (mxy : edge m x y = true) : P.d x y = Q.d x y :=
    ((p.read _ _).mp mxy).trans ((q.read _ _).mp mxy).symm
  have add (y) (hy : y ∈ [a,b,c,d]) : P.d x y = Q.d x y := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact same _ xa
    · exact same _ xb
    · exact hc
    exact same _ xd
  intro i hi j hj
  rcases List.mem_cons.mp hi with rfl|k
  · rcases List.mem_cons.mp hj with rfl|l
    · rw [P.self,Q.self]
    exact add _ l
  rcases List.mem_cons.mp hj with rfl|l
  · rw [P.symm,Q.symm]; exact add _ k
  exact e _ k _ l

end
end Eight.Quad
