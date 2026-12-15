import Eight.Relative

/-! Reconstruction under a relative star sign hypothesis. -/
namespace Eight.Rebuild
noncomputable section
open Masks

variable {P Q : Model} {L : List Site} {m : Mask} {u : Step}

theorem anchored (p : P.realizes m) (q : Q.realizes m) (s : P.X.Screen)
    (orient : Relative P Q m) (hu : StarAt m u) (r : List Step)
    (ok : check m L r = true) (e : Agree P Q L) (inside : Inside L u) :
    ∀ i j, P.d i j = Q.d i j := by
  induction r generalizing L with
  | nil =>
    have all : ∀ i : Site, i ∈ L := of_decide_eq_true ok
    exact fun i j => e _ (all i) _ (all j)
  | cons t r ih =>
    change (usable m L t && check m (t.1 :: L) r) = true at ok
    obtain ⟨ht,hr⟩ := Bool.and_eq_true _ _ |>.mp ok
    exact ih hr (e.by_relative p q s orient hu inside ht)
      ⟨List.mem_cons_of_mem _ inside.1,List.mem_cons_of_mem _ inside.2.1,
       List.mem_cons_of_mem _ inside.2.2.1,List.mem_cons_of_mem _ inside.2.2.2⟩

def Model.firstFlag (P : Model) (L : List Site) : List Step → Bool
  | [] => false
  | t :: _ => P.flag L t

theorem one_bit (p : P.realizes m) (q : Q.realizes m) (s : P.X.Screen)
    (orient : Relative P Q m) (r : List Step) (ok : check m L r = true) (e : Agree P Q L)
    (same : P.firstFlag L r = Q.firstFlag L r) : ∀ i j, P.d i j = Q.d i j := by
  cases r with
  | nil =>
    have all : ∀ i : Site, i ∈ L := of_decide_eq_true ok
    exact fun i j => e _ (all i) _ (all j)
  | cons t r =>
    change (usable m L t && check m (t.1 :: L) r) = true at ok
    obtain ⟨ht,hr⟩ := Bool.and_eq_true _ _ |>.mp ok
    obtain ⟨hu,vis⟩ := usable_iff.mp ht
    have mat : Match P Q t.2 t.1 :=
      ⟨((p _ _).mp hu.2.1).trans ((q _ _).mp hu.2.1).symm,
       ((p _ _).mp hu.2.2.1).trans ((q _ _).mp hu.2.2.1).symm,
       ((p _ _).mp hu.2.2.2).trans ((q _ _).mp hu.2.2.2).symm⟩
    exact anchored p q s orient hu r hr (e.extend vis hu.1 mat same)
      ⟨List.mem_cons_self,List.mem_cons_of_mem _ vis.1,List.mem_cons_of_mem _ vis.2.1,
        List.mem_cons_of_mem _ vis.2.2⟩

theorem pending_one_bit (e : Row) (he : e ∈ Rim.pending) :
    ∃ (L : List Site) (r : List Step), (e,L,r) ∈ plans ∧
      (if e.1 = 22 then L.length = 5 ∧ r.length = 3 else L.length = 4 ∧ r.length = 4) ∧
      ∀ P Q : Model, P.realizes e.2 → Q.realizes e.2 → P.X.Screen → Relative P Q e.2 →
        (∀ i ∈ L, ∀ j ∈ L, edge e.2 i j = false → P.d i j = Q.d i j) →
        P.firstFlag L r = Q.firstFlag L r → ∀ i j, P.d i j = Q.d i j := by
  have mem : e ∈ pendingRows := (List.mem_filter.mp (List.mem_filter.mp he).1).1
  obtain ⟨L,r,hp,size,_⟩ := order_exists e mem
  refine ⟨L,r,hp,size,?_⟩
  intro P Q p q s orient base same
  have ok := List.all_eq_true.mp checked _ hp
  simp only [verifyPlan,Bool.and_eq_true] at ok
  apply one_bit p q s orient r ok.1 _ same
  intro i hi j hj
  cases h : edge e.2 i j with
  | false => exact base i hi j hj h
  | true => exact ((p _ _).mp h).trans ((q _ _).mp h).symm

end
end Eight.Rebuild
