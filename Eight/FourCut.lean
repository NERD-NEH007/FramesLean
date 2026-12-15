import Eight.Cut

/-! A four-site component has a contact square and a small total row sum. -/
namespace Eight.Stationary
noncomputable section
open Finset

variable (X : Stationary)

theorem square_cost {i j k l : Site} (ij : i ≠ j) (kl : k ≠ l)
    (ik : X.d i k = 1) (il : X.d i l = 1) (jk : X.d j k = 1) (jl : X.d j l = 1) :
    X.d i j + X.d k l ≤ 5 ∧ X.d i j * X.d k l ≤ 4 := by
  have e := mixed (X.p i) (X.p j) (X.p k) (X.p l) (X.p i) (X.p j) (X.p k) (X.p l)
  have op (x y : V) : B x y = D x y / 2 := by unfold D; ring
  simp only [op,X.coords,X.diag,X.ds j i,X.ds k i,X.ds l i,X.ds k j,X.ds l j,X.ds l k,
    ik,il,jk,jl] at e
  unfold gram4 at e
  have a := X.floor i j ij
  have b := X.floor k l kl
  have hp : 0 < X.d i j * X.d k l := mul_pos (by linarith) (by linarith)
  have hh : X.d i j * X.d k l ≤ 4 := by
    apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [e, sq_nonneg (vol (X.p i) (X.p j) (X.p k) (X.p l))]
  exact ⟨by linarith only [hh,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)],hh⟩

variable {X} {s : Finset Site}

private theorem fourth (hs : X.Closed s) {i j k l : Site}
    (es : s = {i,j,k,l}) (bad : X.d i j ≠ 1) : X.d i k = 1 := by
  obtain ⟨v,vi,vl,hv⟩ := X.second i l
  have hv' := X.contact _ _ hv.ne'
  have vj : v ≠ j := by rintro rfl; contradiction
  have mem := hs.mem (i := i) (by simp [es]) hv
  simp [es,vi,vl,vj] at mem
  exact mem ▸ hv'

theorem Closed.four (hs : X.Closed s) (hc : s.card = 4) :
    ∑ i ∈ s, X.r i < X.S := by
  obtain ⟨i,j,hi,hj,ij,pick⟩ : ∃ i j, i ∈ s ∧ j ∈ s ∧ i ≠ j ∧
      (X.d i j ≠ 1 ∨ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → X.d u v = 1) := by
    by_cases h : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → X.d u v = 1
    · obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < s.card by omega)
      exact ⟨i,j,hi,hj,ne,Or.inr h⟩
    · push Not at h
      obtain ⟨i,hi,j,hj,ne,m⟩ := h
      exact ⟨i,j,hi,hj,ne,Or.inl m⟩
  have mem := mem_erase.mpr ⟨ij.symm,hj⟩
  have two : ((s.erase i).erase j).card = 2 := by
    rw [card_erase_of_mem mem,card_erase_of_mem hi,hc]
  obtain ⟨k,l,kl,eq⟩ := card_eq_two.mp two
  have ek : k ∈ (s.erase i).erase j := by simp [eq]
  have el : l ∈ (s.erase i).erase j := by simp [eq]
  simp only [mem_erase] at ek el
  obtain ⟨kj,ki,hk⟩ := ek
  obtain ⟨lj,li,hl⟩ := el
  have es : s = {i,j,k,l} := by
    rw [← eq,insert_erase mem,insert_erase hi]
  have links : X.d i k = 1 ∧ X.d i l = 1 ∧ X.d j k = 1 ∧ X.d j l = 1 := by
    rcases pick with h|h
    · have h' : X.d j i ≠ 1 := by rw [X.ds]; exact h
      have e2 : s = {i,j,l,k} := by rw [es,pair_comm k l]
      have e3 : s = {j,i,k,l} := by rw [es,insert_comm i j]
      have e4 : s = {j,i,l,k} := by rw [e3,pair_comm k l]
      exact ⟨fourth hs es h,fourth hs e2 h,fourth hs e3 h',fourth hs e4 h'⟩
    · exact ⟨h _ hi _ hk ki.symm,h _ hi _ hl li.symm,h _ hj _ hk kj.symm,h _ hj _ hl lj.symm⟩
  obtain ⟨u,v,w,z⟩ := links
  have cost := (X.square_cost ij kl u v w z).1
  have ub : (∑ a ∈ s, ∑ b ∈ s, X.d b a) ≤ 18 := by
    simp [es,ij,ki.symm,li.symm,kj.symm,lj.symm,kl,X.diag,X.ds j i,X.ds k i,X.ds l i,
      X.ds k j,X.ds l j,X.ds l k,u,v,w,z]
    linarith
  have low := X.lower
  by_contra! hn
  have hp : X.S^2 ≤ (∑ i ∈ s, X.r i)^2 := pow_le_pow_left₀ (by linarith) hn 2
  nlinarith only [hp,hs.square,low,sq_nonneg ((∑ i ∈ s, X.r i)-X.S),
    mul_le_mul_of_nonneg_left ub (show 0 ≤ 2*X.S by linarith),
    mul_pos (show 0 < X.S by linarith) (show 0 < X.S-36 by linarith)]

end
end Eight.Stationary
