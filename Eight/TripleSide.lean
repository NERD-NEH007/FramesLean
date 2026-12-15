import Eight.Separator

namespace Eight.Stationary
noncomputable section
open Finset

theorem remaining_site {U : Finset Site} (hc : U.card = 3)
    {x y : Site} (hx : x ∈ U) (hy : y ∈ U) (xy : x ≠ y) :
    ∃ z ∈ U, x ≠ z ∧ y ≠ z ∧ U = {x,y,z} := by
  have mem := mem_erase.mpr ⟨xy.symm,hy⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((U.erase x).erase y).card by
    rw [card_erase_of_mem mem,card_erase_of_mem hx,hc]; decide)
  simp only [mem_erase] at hz
  refine ⟨z,hz.2.2,hz.2.1.symm,hz.1.symm,?_⟩
  apply Eq.symm
  exact eq_of_subset_of_card_le (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz.2.2)))
    (by rw [hc,card_eq_three.mpr ⟨x,y,z,xy,hz.2.1.symm,hz.1.symm,rfl⟩])

namespace Island
variable {X : Stationary} {a b : Site} {U : Finset Site} (h : X.Island a b U)
include h

theorem attached (hc : U.card = 3) {x : Site} (hx : x ∈ U) :
    X.d a x = 1 ∨ X.d b x = 1 := by
  rw [X.ds a x,X.ds b x]
  by_cases e : X.d x a = 1
  · exact Or.inl e
  exact Or.inr (h.force hc hx (by simp) (ne_of_mem_of_not_mem hx h.aout) e (by simp)
    (ne_of_mem_of_not_mem hx h.bout) h.ab.symm)

theorem two (hc : U.card = 3) {x y : Site} (hx : x ∈ U) (hy : y ∈ U) (xy : x ≠ y) :
    X.d a x = 1 ∨ X.d a y = 1 := by
  by_contra! miss
  obtain ⟨z,hz,xz,yz,e⟩ := remaining_site hc hx hy xy
  have part (i) (hi : i ∈ U) (mi : X.d a i ≠ 1) (j) (hj : j ∈ U) (ij : i ≠ j)
      (iz : i ≠ z) (t : U = {i,j,z}) :
      X.d i j = 1 ∧ X.d i z = 1 ∧ X.d i b = 1 ∧
        ∀ k, X.d i k = 1 → k = j ∨ k = z ∨ k = b := by
    have only (k : Site) (ik : X.d i k = 1) : k ∈ insert b U :=
      mem_of_mem_insert_of_ne (h.inside hi k ik)
        (by rintro rfl; exact mi ((X.ds _ _).trans ik))
    have sz : (insert b U).card ≤ 4 := by rw [card_insert_of_notMem h.bout,hc]
    have all {k : Site} := h.filled (k := k) (mem_insert_of_mem hi) sz only
    refine ⟨all (mem_insert_of_mem hj) ij,all (mem_insert_of_mem hz) iz,
      all (mem_insert_self _ _) (ne_of_mem_of_not_mem hi h.bout),?_⟩
    intro k ik
    have hk := only k ik
    simp only [t,mem_insert,mem_singleton,(X.distinct ik).symm,false_or] at hk
    tauto
  obtain ⟨p,q,r,t⟩ := part x hx miss.1 y hy xy xz e
  obtain ⟨_,l,m,n⟩ := part y hy miss.2 x hx xy.symm yz (e.trans (insert_comm _ _ _))
  exact h.strong.no_diamond x y z b ⟨p,q,r,l,m,ne_of_mem_of_not_mem hz h.bout,t,n⟩

theorem common (hc : U.card = 3) : ∃ s ∈ U, X.d a s = 1 ∧ X.d b s = 1 := by
  obtain ⟨x,y,z,xy,xz,yz,e⟩ := card_eq_three.mp hc
  have hx : x ∈ U := by simp [e]
  have hy : y ∈ U := by simp [e]
  have hz : z ∈ U := by simp [e]
  by_cases ax : X.d a x = 1
  · by_cases bx : X.d b x = 1
    · exact ⟨x,hx,ax,bx⟩
    rcases h.two hc hy hz yz with p|p
    · exact ⟨y,hy,p,(h.rev.two hc hx hy xy).resolve_left bx⟩
    · exact ⟨z,hz,p,(h.rev.two hc hx hz xz).resolve_left bx⟩
  rcases h.rev.two hc hy hz yz with p|p
  · exact ⟨y,hy,(h.two hc hx hy xy).resolve_left ax,p⟩
  · exact ⟨z,hz,(h.two hc hx hz xz).resolve_left ax,p⟩

theorem missing (hc : U.card = 3) {x y : Site} (hx : x ∈ U) (hy : y ∈ U)
    (xy : x ≠ y) (miss : X.d x y ≠ 1) :
    X.d a x = 1 ∧ X.d b x = 1 ∧ ∀ z ∈ U, x ≠ z → y ≠ z → X.d z x = 1 := by
  have eq {k : Site} := h.force (k := k) hc hx (by simp [hy]) xy miss
  rw [X.ds a x,X.ds b x]
  refine ⟨eq (by simp) (ne_of_mem_of_not_mem hx h.aout)
    (ne_of_mem_of_not_mem hy h.aout).symm,
    eq (by simp) (ne_of_mem_of_not_mem hx h.bout) (ne_of_mem_of_not_mem hy h.bout).symm,?_⟩
  intro z hz xz yz
  rw [X.ds]
  exact eq (by simp [hz]) xz yz.symm

theorem facing (hc : U.card = 3) : ∃ s u v, U = {s,u,v} ∧ s ≠ u ∧ s ≠ v ∧ u ≠ v ∧
    X.d a s = 1 ∧ X.d b s = 1 ∧ X.d s u = 1 ∧
    (X.d s v = 1 ∨ (X.d a v = 1 ∧ X.d b v = 1)) := by
  obtain ⟨s,hs,as',bs⟩ := h.common hc
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (U.erase s).card by rw [card_erase_of_mem hs,hc]; decide)
  obtain ⟨us,hu⟩ := mem_erase.mp hu
  obtain ⟨v,hv,sv,uv,e⟩ := remaining_site hc hs hu us.symm
  by_cases su : X.d s u = 1
  · refine ⟨s,u,v,e,us.symm,sv,uv,as',bs,su,?_⟩
    by_cases t : X.d s v = 1
    · exact Or.inl t
    have p := h.missing hc hv hs sv.symm (by rwa [X.ds])
    exact Or.inr ⟨p.1,p.2.1⟩
  have p := h.missing hc hu hs us (by rwa [X.ds])
  exact ⟨s,v,u,by rw [e,show ({u,v} : Finset Site) = {v,u} from pair_comm _ _],
    sv,us.symm,uv.symm,as',bs,(X.ds _ _).trans ((h.missing hc hs hu us.symm su).2.2 v hv sv uv),
    Or.inr ⟨p.1,p.2.1⟩⟩

end Island
end
end Eight.Stationary
