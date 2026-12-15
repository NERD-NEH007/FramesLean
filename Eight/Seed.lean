import Eight.TwoFaces

/-! A verified four-site starting set, with no choice of orientation bit. -/
namespace Eight.Seed
open Rebuild Masks Quad

abbrev Record := Row × Step × Option Site × List Step

def base (q : Step) := [q.1,q.2.1,q.2.2.1,q.2.2.2]

def verify : Record → Bool
  | (e,(a,b,c,d),none,r) =>
    decide (sep (b,c,d)) && edge e.2 a b && edge e.2 a c && edge e.2 a d &&
      check e.2 [a,b,c,d] r
  | (e,(a,b,c,d),some x,r) =>
    decide (Hinge e.2 a b c d x) && check e.2 [x,a,b,c,d] r

def Fixes (e : Row) (L : List Site) : Prop :=
  ∀ P Q : Model, P.realizes e.2 → Q.realizes e.2 → P.X.Screen → Q.X.Screen →
    (∀ i ∈ L, ∀ j ∈ L, edge e.2 i j = false → P.d i j = Q.d i j) →
    ∀ i j, P.d i j = Q.d i j

theorem sound (w : Record) (he : w.1 ∈ Rim.pending) (ok : verify w = true) :
    Fixes w.1 (base w.2.1) := by
  obtain ⟨e,⟨a,b,c,d⟩,v,r⟩ := w
  change e ∈ Rim.pending at he
  change Fixes e [a,b,c,d]
  intro P Q p q hp hq partials
  have o := Quad.relative e he p q hp hq
  have same : Agree P Q [a,b,c,d] := by
    intro i hi j hj
    cases h : edge e.2 i j with
    | false => exact partials i hi j hj h
    | true => exact ((p _ _).mp h).trans ((q _ _).mp h).symm
  cases v with
  | none =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨s,ab⟩,ac⟩,ad⟩,k⟩ := ok
    have t : StarAt e.2 (a,b,c,d) := ⟨s,ab,ac,ad⟩
    exact anchored p q hp o t r k same (by simp [Inside,seen])
  | some x =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨h,k⟩ := ok
    have full := hinge_agree (P := P) (Q := Q) ⟨p,hp⟩ ⟨q,hq⟩ h same
    obtain ⟨ab,_,_,xa,xb,xd,da,db,_⟩ := h
    have t : StarAt e.2 (x,a,b,d) :=
      ⟨⟨(Drawing.mk p hp).ne ab,da.symm,db.symm⟩,xa,xb,xd⟩
    exact anchored p q hp o t r k full (by simp [Inside,seen])

end Eight.Seed
