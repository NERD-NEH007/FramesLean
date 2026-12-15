import Eight.Cut

/-! Contact triangles require high total row mass, without a sharp deletion theorem. -/
namespace Eight.Stationary
noncomputable section
open Finset
variable (X : Stationary)

private theorem signs {a b c : ℝ} : 0 ≤ a*b ∨ 0 ≤ a*c ∨ 0 ≤ b*c := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb <;>
    rcases le_total 0 c with hc|hc <;> first
      | exact Or.inl (mul_nonneg ha hb)
      | exact Or.inl (mul_nonneg_of_nonpos_of_nonpos ha hb)
      | exact Or.inr (Or.inl (mul_nonneg ha hc))
      | exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos ha hc))
      | exact Or.inr (Or.inr (mul_nonneg hb hc))
      | exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos hb hc))

private theorem paired (s : Finset Site) (hs : 5 ≤ s.card) (u h : Site → ℝ)
    (low : ∀ i ∈ s, 3 ≤ u i)
    (link : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ h i*h j → 8 ≤ u i+u j) :
    3*(s.card:ℝ)+4 ≤ ∑ i ∈ s, u i := by
  have get (t : Finset Site) (ht : t ⊆ s) (hc : 2 < t.card) :
      ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ 8 ≤ u x + u y := by
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp hc
    rcases signs (a := h x) (b := h y) (c := h z) with h1|h1|h1
    · exact ⟨x,hx,y,hy,xy,link _ (ht hx) _ (ht hy) xy h1⟩
    · exact ⟨x,hx,z,hz,xz,link _ (ht hx) _ (ht hz) xz h1⟩
    · exact ⟨y,hy,z,hz,yz,link _ (ht hy) _ (ht hz) yz h1⟩
  let e := fun i => u i-3
  have nn (i) (hi : i ∈ s) : 0 ≤ e i := sub_nonneg.mpr (low i hi)
  obtain ⟨x,hx,y,hy,xy,hxy⟩ := get s (Subset.refl _) (by omega)
  have hy' := mem_erase.mpr ⟨xy.symm,hy⟩
  let t := (s.erase x).erase y
  have ht : t ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
  have card : 2 < t.card := by
    unfold t
    rw [card_erase_of_mem hy',card_erase_of_mem hx]
    omega
  obtain ⟨a,ha,b,hb,ab,hab⟩ := get t ht card
  have hb' := mem_erase.mpr ⟨ab.symm,hb⟩
  have pos : 0 ≤ ∑ i ∈ (t.erase a).erase b, e i :=
    sum_nonneg (fun i hi => nn i (ht (mem_erase.mp (mem_erase.mp hi).2).2))
  have big : 4 ≤ ∑ i ∈ s, e i := by
    have sx := sum_erase_add s e hx
    have sy : (∑ i ∈ t, e i) + e y = ∑ i ∈ s.erase x, e i := sum_erase_add _ _ hy'
    have sa := sum_erase_add t e ha
    have sb := sum_erase_add _ e hb'
    have h1 : 2 ≤ e x + e y := by unfold e; linarith
    have h2 : 2 ≤ e a + e b := by unfold e; linarith
    linarith only [sx,sy,sa,sb,pos,h1,h2]
  simp only [e,sum_sub_distrib,sum_const,nsmul_eq_mul] at big
  linarith

private theorem height_pair {x y a b : ℝ}
    (hx : 3 ≤ x) (hy : 3 ≤ y) (ha : (6-x)*(x-2) ≤ a^2) (hb : (6-y)*(y-2) ≤ b^2)
    (hc : a*b ≤ (x-2)*(y-2)) (hp : 0 ≤ a*b) : 8 ≤ x+y := by
  by_contra! hn
  have he := mul_le_mul ha hb (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have hf := pow_le_pow_left₀ hp hc 2
  rw [mul_pow] at hf
  have q : 0 < (x-2)*(y-2) := mul_pos (by linarith) (by linarith)
  linarith only [he,hf,mul_pos q (show 0 < 8-x-y by linarith)]

set_option maxHeartbeats 1100000 in
theorem triangle_rows {i j k : Site} (ij : X.d i j = 1) (ik : X.d i k = 1) (jk : X.d j k = 1) :
    25 ≤ X.r i + X.r j + X.r k := by
  let T : Finset Site := {i,j,k}
  let u := fun x => X.d x i + X.d x j + X.d x k
  let h := fun x => heightAt (X.p i) (X.p j) (X.p k) (X.p x)
  have ne := X.distinct ij
  have nf := X.distinct ik
  have ng := X.distinct jk
  have card : Tᶜ.card = 5 := by
    have hc : T.card = 3 := card_eq_three.mpr ⟨i,j,k,ne,nf,ng,rfl⟩
    rw [card_compl,hc]
    rfl
  have lo (x) (hx : x ∈ Tᶜ) : 1 ≤ X.d x i ∧ 1 ≤ X.d x j ∧ 1 ≤ X.d x k := by
    simp [T] at hx
    exact ⟨X.floor _ _ hx.1,X.floor _ _ hx.2.1,X.floor _ _ hx.2.2⟩
  have low (x) (hx : x ∈ Tᶜ) : 3 ≤ u x := by unfold u; linarith [(lo x hx).1,(lo x hx).2.1,(lo x hx).2.2]
  have block (x y) : h x * h y = u x * u y -
      2*(X.d x i*X.d y i+X.d x j*X.d y j+X.d x k*X.d y k) - 2*X.d x y := by
    have hh := triangle_identity ((X.coords i i).trans (X.diag i))
      ((X.coords j j).trans (X.diag j)) ((X.coords k k).trans (X.diag k))
      ((X.coords i j).trans ij) ((X.coords i k).trans ik) ((X.coords j k).trans jk)
      (X.p x) (X.p y)
    simp only [X.coords] at hh
    exact hh
  have sq (x) (hx : x ∈ Tᶜ) : (6-u x)*(u x-2) ≤ h x ^ 2 := by
    obtain ⟨p,q,r⟩ := lo x hx
    have hh := block x x
    rw [X.diag] at hh
    unfold u at hh ⊢
    linarith only [hh,mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr q),
      mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr r), mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr r)]
  have big := paired Tᶜ card.ge u h low (by
    intro x hx y hy hxy hp
    apply height_pair (low x hx) (low y hy) (sq x hx) (sq y hy) _ hp
    obtain ⟨p,q,r⟩ := lo x hx
    obtain ⟨l,m,n⟩ := lo y hy
    rw [block]
    unfold u
    linarith only [X.floor _ _ hxy,mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr l),
      mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr m),mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr n)])
  rw [card] at big
  norm_num at big
  have all : ∑ x, u x = X.r i + X.r j + X.r k := by
    simp only [u, X.ds _ i,X.ds _ j,X.ds _ k,sum_add_distrib,X.rows]
  have int : ∑ x ∈ T, u x = 6 := by
    simp [T,u,ne,nf,ng,X.diag,ij,ik,jk,X.ds j i,X.ds k i,X.ds k j]
    norm_num
  linarith only [sum_compl_add_sum T u,big,all,int]

end
end Eight.Stationary
