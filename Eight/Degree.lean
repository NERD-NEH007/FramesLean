import Eight.HingeCut
import Eight.Screen

/-! At every maximizer the contact graph has minimum degree at least three.
On eight sites this and the four-clique exclusion imply biconnectivity. -/
namespace Eight
noncomputable section
open Finset Matrix FramesCeiling CeilingProof

namespace Stationary

def Three (X : Stationary) : Prop :=
  ∀ i, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ X.d i a = 1 ∧ X.d i b = 1 ∧ X.d i c = 1

def Biconnected (X : Stationary) : Prop :=
  ∀ (v : Site) (U : Finset Site), U.Nonempty → v ∉ U → (insert v U)ᶜ.Nonempty →
    ∃ i ∈ U, ∃ j ∉ insert v U, X.d i j = 1

variable {X : Stationary}

theorem three_of_frame (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8)
    (eq : ∀ i j, X.d i j * opt = readSq (colsOf F i) (colsOf F j))
    (bounds : X.RowBounds) : X.Three := by
  intro i
  obtain ⟨a,b,_,_,ab,p,q⟩ := X.neighbors i
  have ia := X.contact _ _ p.ne'
  have ib := X.contact _ _ q.ne'
  by_contra bad
  have two : X.TwoContacts i a b := by
    refine ⟨ia,ib,ab,?_⟩
    intro c ic
    by_contra! hn
    exact bad ⟨a,b,c,ab,hn.1.symm,hn.2.symm,ia,ib,ic⟩
  exact (two.delta_lt bounds).not_ge (phase_minimum F hf hm eq two)

theorem Three.side (h : X.Three) (bounds : X.RowBounds) {v : Site} {U : Finset Site}
    (hu : U.Nonempty) (hv : v ∉ U)
    (closed : ∀ i ∈ U, ∀ j, X.d i j = 1 → j ∈ insert v U) : 4 ≤ U.card := by
  by_contra! small
  have sz : (insert v U).card ≤ 4 := by rw [card_insert_of_notMem hv]; omega
  have all (i) (hi : i ∈ U) (j) (hj : j ∈ insert v U) (ij : i ≠ j) : X.d i j = 1 := by
    obtain ⟨a,b,c,ab,ac,bc,ia,ib,ic⟩ := h i
    have sub : ({i,a,b,c} : Finset Site) ⊆ insert v U :=
      insert_subset (mem_insert_of_mem hi) (insert_subset (closed i hi a ia)
        (insert_subset (closed i hi b ib) (singleton_subset_iff.mpr (closed i hi c ic))))
    have eq := eq_of_subset_of_card_le sub (sz.trans_eq
      (card_eq_four.mpr ⟨i,a,b,c,X.distinct ia,X.distinct ib,X.distinct ic,ab,ac,bc,rfl⟩).symm)
    rw [← eq] at hj
    simp only [mem_insert,mem_singleton,ij.symm,false_or] at hj
    rcases hj with (rfl|rfl|rfl) <;> assumption
  obtain ⟨i,hi⟩ := hu
  obtain ⟨a,b,c,ab,ac,bc,ia,ib,ic⟩ := h i
  have edge (x y : Site) (ix : X.d i x = 1) (iy : X.d i y = 1) (xy : x ≠ y) :
      X.d x y = 1 := by
    have hx := closed i hi x ix
    have hy := closed i hi y iy
    rcases mem_insert.mp hx with hx|hx
    · subst x
      rw [X.ds]
      exact all _ (mem_of_mem_insert_of_ne hy xy.symm) _ (mem_insert_self _ _) xy.symm
    exact all _ hx _ hy xy
  exact bounds.no_clique ia ib (edge _ _ ia ib ab) ic (edge _ _ ia ic ac) (edge _ _ ib ic bc)

theorem Three.biconnected (h : X.Three) (bounds : X.RowBounds) : X.Biconnected := by
  intro v U hu hv hc
  by_contra! bad
  have l := h.side bounds hu hv (by
    intro i hi j ij
    exact Classical.byContradiction fun n => bad i hi j n ij)
  have hn : v ∉ (insert v U)ᶜ := by simp
  have r := h.side bounds hc hn (by
    intro i hi j ij
    by_cases jv : j = v
    · exact mem_insert.mpr (.inl jv)
    apply mem_insert_of_mem
    apply mem_compl.mpr
    intro hj
    exact bad j (mem_of_mem_insert_of_ne hj jv) i (mem_compl.mp hi) ((X.ds j i).trans ij))
  rw [card_compl,card_insert_of_notMem hv] at r
  change 4 ≤ 8 - (U.card + 1) at r
  omega

end Stationary

theorem degree_structure (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) :
    ∃ X : Stationary, X.S = 1 / M ℂ 2 8 ∧
      (∀ i j, X.d i j * M ℂ 2 8 = minor F i j) ∧ X.Screen ∧ X.Three ∧ X.Biconnected := by
  obtain ⟨X,s,e,b⟩ := maximizer_structure F hf hm
  have h := Stationary.three_of_frame F hf hm (X := X)
    (fun i j => (e i j).trans (read_matrix _ _ _).symm) b.bounds
  exact ⟨X,s,e,b,h,h.biconnected b.bounds⟩

theorem contact_degree (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) (i : Site) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      minor F i a = M ℂ 2 8 ∧ minor F i b = M ℂ 2 8 ∧ minor F i c = M ℂ 2 8 := by
  obtain ⟨X,_,e,_,h,_⟩ := degree_structure F hf hm
  obtain ⟨a,b,c,ab,ac,bc,ia,ib,ic⟩ := h i
  exact ⟨a,b,c,ab,ac,bc,by rw [← e,ia,one_mul],by rw [← e,ib,one_mul],by rw [← e,ic,one_mul]⟩

theorem contact_biconnected (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) (v : Site) (U : Finset Site)
    (hu : U.Nonempty) (hv : v ∉ U) (hc : (insert v U)ᶜ.Nonempty) :
    ∃ i ∈ U, ∃ j ∉ insert v U, minor F i j = M ℂ 2 8 := by
  obtain ⟨X,_,e,_,_,h⟩ := degree_structure F hf hm
  obtain ⟨i,hi,j,hj,ij⟩ := h v U hu hv hc
  exact ⟨i,hi,j,hj,by rw [← e,ij,one_mul]⟩

end
end Eight
