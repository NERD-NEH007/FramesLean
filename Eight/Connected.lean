import Eight.Triangles
import Eight.FourCut

/-! The positive support of every stationary system is connected. -/
namespace Eight.Stationary
noncomputable section
open Finset
variable {X : Stationary} {s : Finset Site}

private theorem edge_three (hs : X.Closed s) {i j k : Site}
    (es : s = {i,j,k}) : X.d i j = 1 := by
  obtain ⟨v,vi,vk,hv⟩ := X.second i k
  have mem := hs.mem (i := i) (by simp [es]) hv
  simp [es,vi,vk] at mem
  subst v
  exact X.contact _ _ hv.ne'

theorem Closed.at_least_four (hs : X.Closed s) (hne : s.Nonempty) : 4 ≤ s.card := by
  have l := hs.three hne
  by_contra! h
  obtain ⟨i,j,k,ij,ik,jk,es⟩ := card_eq_three.mp (show s.card = 3 by omega)
  have a := edge_three hs es
  have b := edge_three hs (show s = {i,k,j} by rw [es,pair_comm j k])
  have c := edge_three hs (show s = {j,k,i} by rw [es,insert_comm i j,pair_comm i k])
  have big : 25 ≤ ∑ i ∈ s, X.r i := by
    simpa [es,ij,ik,jk,add_assoc] using X.triangle_rows a b c
  have e : (∑ x ∈ s, ∑ y ∈ s, X.d y x) = 6 := by
    simp [es,ij,ik,jk,X.diag,X.ds j i,X.ds k i,X.ds k j,a,b,c]
    norm_num
  have eq := hs.square
  rw [e] at eq
  nlinarith only [eq,X.upper,big]

theorem connected (X : Stationary) (s : Finset Site) (h : s.Nonempty) (hc : sᶜ.Nonempty) :
    ∃ i ∈ s, ∃ j ∉ s, 0 < X.a i j := by
  by_contra! hn
  have cl : X.Closed s := fun i hi j hj => le_antisymm (hn i hi j hj) (X.nn i j)
  have k := cl.at_least_four h
  have l := cl.compl.at_least_four hc
  have eq : sᶜ.card = 8-s.card := card_compl _
  have lt := cl.four (by omega)
  have lt' := cl.compl.four (by omega)
  linarith only [lt,lt',sum_add_sum_compl s X.r,X.total]

end
end Eight.Stationary
