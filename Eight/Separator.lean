import Eight.PolarBlocks

/-! Purely combinatorial consequences of degree three and the diamond exclusion. -/
namespace Eight.Stationary
noncomputable section
open Finset

structure Island (X : Stationary) (a b : Site) (U : Finset Site) : Prop where
  strong : X.StrongScreen
  ab : a ≠ b
  aout : a ∉ U
  bout : b ∉ U
  live : U.Nonempty
  cut : X.Barrier U a b

namespace Island
variable {X : Stationary} {a b : Site} {U : Finset Site} (h : X.Island a b U)
include h

theorem rev : X.Island b a U :=
  ⟨h.strong,h.ab.symm,h.bout,h.aout,h.live,fun i hi j hj t => (h.cut i hi j hj t).symm⟩

theorem inside {i : Site} (hi : i ∈ U) (j : Site) (ij : X.d i j = 1) :
    j ∈ insert a (insert b U) := by
  by_cases hj : j ∈ U
  · simp [hj]
  rcases h.cut i hi j (mem_compl.mpr hj) ij with rfl|rfl <;> simp

theorem filled {i : Site} {T : Finset Site}
    (mem : i ∈ T) (small : T.card ≤ 4)
    (all : ∀ j, X.d i j = 1 → j ∈ T) {k : Site} (hk : k ∈ T) (ne : i ≠ k) :
    X.d i k = 1 := by
  obtain ⟨x,y,z,xy,xz,yz,ix,iy,iz⟩ := h.strong.three i
  have sm : ({i,x,y,z} : Finset Site) ⊆ T :=
    insert_subset mem (insert_subset (all x ix)
      (insert_subset (all y iy) (singleton_subset_iff.mpr (all z iz))))
  have e := eq_of_subset_of_card_le sm (small.trans_eq
    (card_eq_four.mpr ⟨i,x,y,z,X.distinct ix,X.distinct iy,X.distinct iz,xy,xz,yz,rfl⟩).symm)
  rw [← e] at hk
  simp only [mem_insert,mem_singleton,ne.symm,false_or] at hk
  rcases hk with rfl|rfl|rfl <;> assumption

theorem large : 3 ≤ U.card := by
  by_contra! small
  have sz : (insert a (insert b U)).card ≤ 4 := by
    rw [card_insert_of_notMem (by simp [h.ab,h.aout]),card_insert_of_notMem h.bout]
    omega
  have full (i) (hi : i ∈ U) (k) (hk : k ∈ insert a (insert b U)) (ne : i ≠ k) :
      X.d i k = 1 :=
    h.filled (by simp [hi]) sz (h.inside hi) hk ne
  obtain ⟨i,hi⟩ := h.live
  obtain ⟨x,y,z,xy,xz,yz,ix,iy,iz⟩ := h.strong.three i
  have four := card_le_card (show ({i,x,y,z} : Finset Site) ⊆ insert a (insert b U) from
    insert_subset (by simp [hi]) (insert_subset (h.inside hi x ix)
      (insert_subset (h.inside hi y iy) (singleton_subset_iff.mpr (h.inside hi z iz)))))
  rw [card_eq_four.mpr ⟨i,x,y,z,X.distinct ix,X.distinct iy,X.distinct iz,xy,xz,yz,rfl⟩,
    card_insert_of_notMem (by simp [h.ab,h.aout]),card_insert_of_notMem h.bout] at four
  obtain ⟨m,n,mn,e⟩ := card_eq_two.mp (show U.card = 2 by omega)
  have hm : m ∈ U := by simp [e]
  have hn : n ∈ U := by simp [e]
  have only (r) (hr : r ∈ U) (t) (et : U = {r,t}) (k) (rk : X.d r k = 1) :
      k = t ∨ k = a ∨ k = b := by
    have hk := h.inside hr k rk
    simp only [et,mem_insert,mem_singleton,(X.distinct rk).symm,false_or] at hk
    tauto
  apply h.strong.no_diamond m n a b
  exact ⟨full m hm n (by simp [hn]) mn,
    full m hm a (by simp) (ne_of_mem_of_not_mem hm h.aout),
    full m hm b (by simp) (ne_of_mem_of_not_mem hm h.bout),
    full n hn a (by simp) (ne_of_mem_of_not_mem hn h.aout),
    full n hn b (by simp) (ne_of_mem_of_not_mem hn h.bout),
    h.ab,only m hm n e,only n hn m (by rw [e,pair_comm])⟩

theorem force (hc : U.card = 3) {i j k : Site} (hi : i ∈ U)
    (hj : j ∈ insert a (insert b U)) (ij : i ≠ j) (miss : X.d i j ≠ 1)
    (hk : k ∈ insert a (insert b U)) (ik : i ≠ k) (kj : k ≠ j) : X.d i k = 1 := by
  let T := insert a (insert b U)
  have sz : T.card = 5 := by
    unfold T
    rw [card_insert_of_notMem (by simp [h.ab,h.aout]),card_insert_of_notMem h.bout,hc]
  refine h.filled (T := T.erase j) (mem_erase.mpr ⟨ij,by simp [T,hi]⟩)
    (by rw [card_erase_of_mem hj,sz]) ?_ (mem_erase.mpr ⟨kj,hk⟩) ik
  intro v iv
  exact mem_erase.mpr ⟨by rintro rfl; contradiction,h.inside hi v iv⟩

end Island
end
end Eight.Stationary
