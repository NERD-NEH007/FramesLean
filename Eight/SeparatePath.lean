import Eight.TripleSide

/-! In a split into two triples, each triple is forced to be a clique. -/
namespace Eight.Stationary
noncomputable section
open Finset

structure Separation (X : Stationary) (a b : Site) (U V : Finset Site) : Prop where
  left : X.Island a b U
  right : X.Island a b V
  off : Disjoint U V
  split : Split a b U V
  sizeL : U.card = 3
  sizeR : V.card = 3

def CompleteSide (X : Stationary) (U : Finset Site) :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → X.d x y = 1

namespace Separation
variable {X : Stationary} {a b : Site} {U V : Finset Site} (h : X.Separation a b U V)
include h

theorem poles : X.Separation b a U V := by
  refine ⟨h.left.rev,h.right.rev,h.off,?_,h.sizeL,h.sizeR⟩
  intro f
  rw [h.split f,add_comm (f a)]

theorem sides : X.Separation a b V U := by
  refine ⟨h.right,h.left,h.off.symm,?_,h.sizeR,h.sizeL⟩
  intro f
  linarith only [sum_add_sum_compl U f,sum_add_sum_compl V f,h.split f]

theorem away {i j : Site} (hi : i ∈ U) (hj : j ∈ V) : 1 < X.d i j := by
  refine lt_of_le_of_ne (X.floor i j (by rintro rfl; exact disjoint_left.mp h.off hi hj)) ?_
  intro t
  have no : j ∉ U := disjoint_right.mp h.off hj
  exact (h.left.cut i hi j (mem_compl.mpr no) t.symm).elim
    (ne_of_mem_of_not_mem hj h.right.aout) (ne_of_mem_of_not_mem hj h.right.bout)

theorem path (ph : X.Phases) {x y z : Site}
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (e : U = {x,y,z})
    (miss : X.d x y ≠ 1) (az : X.d a z = 1) : False := by
  obtain ⟨ax,bx,ex⟩ := h.left.missing h.sizeL hx hy xy miss
  obtain ⟨ay,by',ey⟩ := h.left.missing h.sizeL hy hx xy.symm (by rwa [X.ds])
  obtain ⟨s,u,v,t,su,sv,uv,as',bs,p,q⟩ := h.right.facing h.sizeR
  have hs : s ∈ V := by simp [t]
  have hu : u ∈ V := by simp [t]
  have hv : v ∈ V := by simp [t]
  have w : X.TripleCut a b x y z s u v := by
    refine ⟨h.left.ab,xy,(ne_of_mem_of_not_mem hz h.left.bout).symm,
      (ne_of_mem_of_not_mem hu h.right.aout).symm,(ne_of_mem_of_not_mem hu h.right.bout).symm,
      (ne_of_mem_of_not_mem hv h.right.aout).symm,(ne_of_mem_of_not_mem hv h.right.bout).symm,
      sv,ax,bx,ay,by',az,ex z hz xz yz,ey z hz yz xz,as',bs,p,q,
      h.away hx hs,h.away hy hs,h.away hz hs,h.away hx hv,h.away hy hv,e ▸ h.left.cut,?_⟩
    intro g
    rw [← e,h.split g,t,sum_insert (by simp [su,sv] : s ∉ ({u,v} : Finset Site)),sum_pair uv]
    ring
  exact w.impossible ph h.left.strong.clusters

theorem complete (ph : X.Phases) : X.CompleteSide U := by
  intro x hx y hy xy
  by_contra miss
  obtain ⟨z,hz,xz,yz,e⟩ := remaining_site h.sizeL hx hy xy
  rcases h.left.attached h.sizeL hz with az | bz
  · exact h.path ph hx hy hz xy xz yz e miss az
  · exact h.poles.path ph hx hy hz xy xz yz e miss bz

end Separation
end
end Eight.Stationary
