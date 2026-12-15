import Eight.QuadData4

/-! Exact identification and unconditional relative signs for screened realizations
of all the remaining masks. -/
namespace Eight.Quad
open Rebuild Masks

def certificates := batch1 ++ batch2 ++ batch3 ++ batch4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem identify : certificates.map Prod.fst = Rim.pending := by decide +kernel

theorem passed : certificates.all checkCert = true := by
  simp only [certificates,List.all_append,passed1,passed2,passed3,passed4,Bool.and_true]

theorem relative (e : Row) (he : e ∈ Rim.pending) {P Q : Model} (p : P.realizes e.2)
    (q : Q.realizes e.2) (hp : P.X.Screen) (hq : Q.X.Screen) : Relative P Q e.2 := by
  rw [← identify] at he
  obtain ⟨⟨r,t,w⟩,h,re⟩ := List.mem_map.mp he
  change r = e at re
  subst r
  exact sound _ (List.all_eq_true.mp passed _ h) ⟨p,hp⟩ ⟨q,hq⟩

def OneBit (e : Row) (L : List Site) (r : List Step) : Prop :=
  ∀ P Q : Model, P.realizes e.2 → Q.realizes e.2 → P.X.Screen → Q.X.Screen →
    (∀ i ∈ L, ∀ j ∈ L, edge e.2 i j = false → P.d i j = Q.d i j) →
    P.firstFlag L r = Q.firstFlag L r → ∀ i j, P.d i j = Q.d i j

theorem pending (e : Row) (he : e ∈ Rim.pending) :
    ∃ (L : List Site) (r : List Step), (e,L,r) ∈ plans ∧
      (if e.1 = 22 then L.length = 5 ∧ r.length = 3 else L.length = 4 ∧ r.length = 4) ∧
      OneBit e L r := by
  obtain ⟨L,r,ok,size,k⟩ := pending_one_bit e he
  exact ⟨L,r,ok,size,fun P Q p q hp hq => k P Q p q hp (relative e he p q hp hq)⟩

end Eight.Quad
