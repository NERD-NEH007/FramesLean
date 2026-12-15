import Eight.SeparateTriangle

/-! No graph catalog is needed for three-vertex-connectivity. -/
namespace Eight
noncomputable section
open Finset Matrix FramesCeiling CeilingProof

namespace Stationary

def Triconnected (X : Stationary) : Prop :=
  ∀ a b : Site, a ≠ b → ∀ U : Finset Site, U.Nonempty → a ∉ U → b ∉ U →
    (insert a (insert b U))ᶜ.Nonempty →
    ∃ i ∈ U, ∃ j ∉ insert a (insert b U), X.d i j = 1

theorem triconnected {X : Stationary} (h : X.StrongScreen) (ph : X.Phases) :
    X.Triconnected := by
  intro a b ab U hu ha hb hv
  by_contra! bad
  let V := (insert a (insert b U))ᶜ
  have left : X.Island a b U := by
    refine ⟨h,ab,ha,hb,hu,?_⟩
    intro i hi j hj t
    by_contra! n
    exact bad i hi j (by simp [n.1,n.2,mem_compl.mp hj]) t
  have right : X.Island a b V := by
    refine ⟨h,ab,by simp [V],by simp [V],hv,?_⟩
    intro i hi j hj t
    have e : j ∈ insert a (insert b U) := by simpa [V] using hj
    rcases mem_insert.mp e with ja|e
    · exact Or.inl ja
    rcases mem_insert.mp e with jb|hj
    · exact Or.inr jb
    exact (bad j hj i (mem_compl.mp hi) ((X.ds j i).trans t)).elim
  have off : Disjoint U V := disjoint_left.mpr fun i hi v => mem_compl.mp v (by simp [hi])
  have tail : Split a b U V := by
    intro f
    have t := sum_add_sum_compl (insert a (insert b U)) f
    rw [sum_insert (by simp [ab,ha]),sum_insert hb] at t
    unfold V
    linarith only [t,sum_add_sum_compl U f]
  have sz : V.card = 8 - (U.card + 1 + 1) := by
    unfold V
    rw [card_compl,card_insert_of_notMem (by simp [ab,ha]),card_insert_of_notMem hb]
    rfl
  have l := left.large
  have r := right.large
  have cut : X.Separation a b U V := ⟨left,right,off,tail,by omega,by omega⟩
  exact cut.impossible ph

end Stationary

theorem triple_structure (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) :
    ∃ X : Stationary, X.S = 1 / M ℂ 2 8 ∧
      (∀ i j, X.d i j * M ℂ 2 8 = minor F i j) ∧ X.StrongScreen ∧ X.Triconnected := by
  obtain ⟨X,s,e,h⟩ := strong_structure F hf hm
  have ph : X.Phases := X.phases_of (colsOf F) fun i j => (e i j).trans (read_matrix _ _ _).symm
  exact ⟨X,s,e,h,Stationary.triconnected h ph⟩

theorem contact_triconnected (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8)
    (a b : Site) (ab : a ≠ b) (U : Finset Site) (hu : U.Nonempty) (ha : a ∉ U) (hb : b ∉ U)
    (hv : (insert a (insert b U))ᶜ.Nonempty) :
    ∃ i ∈ U, ∃ j ∉ insert a (insert b U), minor F i j = M ℂ 2 8 := by
  obtain ⟨X,_,e,_,t⟩ := triple_structure F hf hm
  obtain ⟨i,hi,j,hj,ij⟩ := t a b ab U hu ha hb hv
  exact ⟨i,hi,j,hj,by rw [← e,ij,one_mul]⟩

end
end Eight
