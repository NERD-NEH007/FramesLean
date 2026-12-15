import Eight.AnchorBit

/-! A small certificate adds one site at a time using three earlier contacts. -/
namespace Eight.Rebuild
open Masks

instance (A : Anchors) : Decidable (sep A) := by unfold sep; infer_instance
instance (L : List Site) (A : Anchors) : Decidable (seen L A) := by unfold seen; infer_instance

def usable (m : Mask) (L : List Site) (t : Step) : Bool :=
  decide (sep t.2 ∧ seen L t.2) &&
    (edge m t.1 t.2.1 && edge m t.1 t.2.2.1 && edge m t.1 t.2.2.2)

def check (m : Mask) (L : List Site) (r : List Step) : Bool :=
  r.foldr (fun t next K => usable m K t && next (t.1 :: K))
    (fun K => decide (∀ i : Site, i ∈ K)) L

def Model.realizes (P : Model) (m : Mask) : Prop :=
  ∀ i j, edge m i j = true ↔ P.d i j = 1

noncomputable def Model.bits (P : Model) (L : List Site) (r : List Step) : List Bool :=
  r.foldr (fun t next K => P.flag K t :: next (t.1 :: K)) (fun _ => []) L

theorem Model.length (P : Model) (L : List Site) (r : List Step) :
    (P.bits L r).length = r.length := by
  induction r generalizing L with
  | nil => rfl
  | cons t r ih => change (P.flag L t :: P.bits (t.1 :: L) r).length = _; rw [List.length_cons,ih,List.length_cons]

theorem sound {P Q : Model} {m : Mask} (p : P.realizes m) (q : Q.realizes m)
    (L : List Site) (r : List Step) (ok : check m L r = true)
    (base : Agree P Q L) (b : P.bits L r = Q.bits L r) :
    ∀ i j, P.d i j = Q.d i j := by
  induction r generalizing L with
  | nil =>
    have all : ∀ i : Site, i ∈ L := of_decide_eq_true ok
    exact fun i j => base _ (all i) _ (all j)
  | cons t r ih =>
    change (usable m L t && check m (t.1 :: L) r) = true at ok
    simp only [usable,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨n,v⟩,⟨a,c⟩,d⟩,k⟩ := ok
    change P.flag L t :: P.bits (t.1 :: L) r = Q.flag L t :: Q.bits (t.1 :: L) r at b
    rw [List.cons.injEq] at b
    have match1 (i : Site) (e : edge m t.1 i = true) : P.d t.1 i = Q.d t.1 i :=
      ((p _ _).mp e).trans ((q _ _).mp e).symm
    exact ih _ k (base.extend v n ⟨match1 _ a,match1 _ c,match1 _ d⟩ b.1) b.2

abbrev Plan := Row × List Site × List Step

def verifyPlan (p : Plan) : Bool :=
  check p.1.2 p.2.1 p.2.2 &&
  (if p.1.1 = 22 then decide (p.2.1.length = 5 ∧ p.2.2.length = 3)
    else decide (p.2.1.length = 4 ∧ p.2.2.length = 4))

end Eight.Rebuild
