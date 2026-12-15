import Eight.DiamondProjection

/-! No adjacent pair of degree-three vertices can have both remaining neighbors in common. -/
namespace Eight.Stationary
noncomputable section
open Finset

namespace Diamond
variable {X : Stationary} {x y a b : Site} (h : X.Diamond x y a b)
include h

theorem flat (bounds : X.RowBounds) (test : X.ClusterTest) {w : Site} (wx : w ≠ x) (wy : w ≠ y) :
    X.offset x y w = 0 := by
  let f := fun i => X.offset x y w * X.offset x y i
  let g := X.pairAxis x y a b
  have hf : X.FieldEq f 0 := by
    have e := ((X.column_field x).sub (X.column_field y)).scale (X.offset x y w)
    rw [h.equal_rows bounds,sub_self,mul_zero] at e
    exact e
  have hg : X.FieldEq g (2*(X.r a+X.r b)-X.d a b*(X.r x+X.r y)) :=
    (((X.column_field a).add (X.column_field b)).scale 2).sub
      (((X.column_field x).add (X.column_field y)).scale (X.d a b))
  let U := univ.filter (fun i => i ≠ x ∧ i ≠ y ∧ 0 < f i)
  have hu (i) : i ∈ U ↔ i ≠ x ∧ i ≠ y ∧ 0 < f i := by simp [U]
  have bad := X.cut_nonpos U f g (by
    intro i hi j hj p
    obtain ⟨ix,iy,pi⟩ := (hu i).mp hi
    obtain ⟨jx,jy,q⟩ := h.cross bounds w i j ix iy pi p
    exact q (le_of_not_gt fun pj => hj ((hu j).mpr ⟨jx,jy,pj⟩)))
  simp only [hf.flux hg,mul_zero,sub_zero] at bad
  by_contra ne
  have hw : w ∈ U := (hu w).mpr ⟨wx,wy,mul_self_pos.mpr ne⟩
  exact bad.not_gt (Finset.sum_pos (fun i hi => mul_pos ((hu i).mp hi).2.2
    (h.sum_pos test bounds)) ⟨w,hw⟩)

theorem impossible (bounds : X.RowBounds) (test : X.ClusterTest) : False := by
  have hx := X.distinct h.xy
  have hc : ({x,y,a,b} : Finset Site).card = 4 :=
    card_eq_four.mpr ⟨x,y,a,b,hx,X.distinct h.xa,X.distinct h.xb,X.distinct h.ya,
      X.distinct h.yb,h.ab,rfl⟩
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ({x,y,a,b} : Finset Site)ᶜ.card by
    rw [card_compl,hc]; decide)
  simp only [mem_compl,mem_insert,mem_singleton,not_or] at hw
  obtain ⟨wx,wy,wa,wb⟩ := hw
  have neg (k : Site) (kx : k ≠ x) (ky : k ≠ y) (ka : k ≠ a) (kb : k ≠ b) :
      X.pairAxis x y a b k < 0 :=
    h.flat_negative bounds kx ky ka kb (h.flat bounds test kx ky)
  have nonpos (k : Site) (hk : k ∈ ({x,y} : Finset Site)ᶜ) : X.pairAxis x y a b k ≤ 0 := by
    simp only [mem_compl,mem_insert,mem_singleton,not_or] at hk
    by_cases ka : k = a
    · subst k
      simp only [pairAxis,X.diag,X.ds a x,X.ds a y,h.xa,h.ya]
      linarith
    by_cases kb : k = b
    · subst k
      simp only [pairAxis,X.diag,X.ds b x,X.ds b y,X.ds b a,h.xb,h.yb]
      linarith
    exact (neg _ hk.1 hk.2 ka kb).le
  have lt := sum_neg' nonpos ⟨w,by simp [wx,wy],neg w wx wy wa wb⟩
  have e := test {x,y} a b h.ab (by
    intro i hi k hk ik
    simp only [mem_insert,mem_singleton] at hi
    simp only [mem_compl,mem_insert,mem_singleton,not_or] at hk
    rcases hi with rfl|rfl
    · exact (h.onlyX k ik).resolve_left hk.2
    · exact (h.onlyY k ik).resolve_left hk.1)
  apply lt.not_ge
  refine e.trans_eq (sum_congr rfl ?_)
  intro k _
  rw [sum_pair hx,h.xa,h.xb,h.ya,h.yb,X.ds a k,X.ds b k,X.ds x k,X.ds y k]
  unfold pairAxis
  ring

end Diamond
end
end Eight.Stationary
