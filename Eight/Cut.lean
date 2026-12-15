import Eight.Stationary

/-! A cut with no positive multiplier must balance separately. -/
namespace Eight.Stationary
noncomputable section
open Finset

variable (X : Stationary)

theorem ds (i j : Site) : X.d i j = X.d j i := by rw [← X.coords,← X.coords,D_comm]

theorem row_min (i : Site) : 7 ≤ X.r i := by
  have h : (∑ j : Site, (if i = j then (0:ℝ) else 1)) ≤ ∑ j, X.d i j := by
    apply sum_le_sum
    intro j _
    split
    · subst j; exact (X.diag i).ge
    · exact X.floor _ _ (by assumption)
  have e (j : Site) : (if i = j then (0:ℝ) else 1) = 1 - if i = j then 1 else 0 := by
    split <;> simp
  simp only [e,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,X.rows] at h
  norm_num [Site] at h
  exact h

theorem a_diag (i : Site) : X.a i i = 0 := by
  by_contra hn
  linarith [X.contact _ _ hn,X.diag i]

theorem distinct {i j : Site} (h : X.d i j = 1) : i ≠ j := by
  rintro rfl
  linarith [X.diag i]

theorem second (i k : Site) : ∃ j, j ≠ i ∧ j ≠ k ∧ 0 < X.a i j := by
  by_contra! bad
  have e (j) (hne : j ≠ k) : X.a i j = 0 := by
    by_cases eq : j = i
    · subst j; exact X.a_diag i
    exact le_antisymm (bad j eq hne) (X.nn _ _)
  have ht := X.load i
  rw [sum_eq_single k (fun j _ ne => e j ne) (by simp)] at ht
  have hr := X.row_min i
  have hc := X.contact i k (show X.a i k ≠ 0 by linarith)
  have h := X.equilibrium i k
  rw [sum_eq_single k (fun j _ ne => by rw [e j ne,zero_mul]) (by simp),
    ht,hc,X.diag,mul_zero,sub_zero,mul_one,mul_one] at h
  nlinarith only [h,hr,X.row_min k,X.upper,
    mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (X.row_min k))]

theorem neighbors (i : Site) : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 0 < X.a i j ∧ 0 < X.a i k := by
  obtain ⟨j,hj,_,h1⟩ := X.second i i
  obtain ⟨k,hk,hkj,h2⟩ := X.second i j
  exact ⟨j,k,hj.symm,hk.symm,hkj.symm,h1,h2⟩

def Closed (s : Finset Site) := ∀ i ∈ s, ∀ j ∉ s, X.a i j = 0

variable {X} {s : Finset Site}

theorem Closed.compl (hs : X.Closed s) : X.Closed sᶜ := by
  intro i hi j hj
  rw [X.symm]
  exact hs _ (by simpa using hj) _ (mem_compl.mp hi)

theorem Closed.mem (hs : X.Closed s) {i j : Site} (hi : i ∈ s) (h : 0 < X.a i j) : j ∈ s :=
  Classical.byContradiction fun hj => h.ne' (hs i hi j hj)

theorem Closed.three (hs : X.Closed s) (hne : s.Nonempty) : 3 ≤ s.card := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨j,k,hij,hik,hjk,hj,hk⟩ := X.neighbors i
  exact two_lt_card.mpr ⟨i,hi,j,hs.mem hi hj,k,hs.mem hi hk,hij,hik,hjk⟩

theorem Closed.balance (hs : X.Closed s) (k : Site) :
    2*X.S*(∑ i ∈ s, X.d i k) = (∑ i ∈ s, X.r i)*X.r k := by
  let b := fun i j => X.a i j*(X.r j*X.d i k-X.r i*X.d j k)
  have h (i) (hi : i ∈ s) : (∑ j ∈ s, b i j) = 2*X.S*X.d i k-X.r i*X.r k := by
    rw [sum_subset (subset_univ s) (fun j _ hj => by simp [b,hs i hi j hj])]
    exact X.equilibrium i k
  have z : (∑ i ∈ s, ∑ j ∈ s, b i j) = -(∑ i ∈ s, ∑ j ∈ s, b i j) := by
    conv_rhs => rw [sum_comm,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    simp only [b,X.symm j i]
    ring
  rw [sum_congr rfl h,sum_sub_distrib,← mul_sum,← sum_mul] at z
  linarith

theorem Closed.square (hs : X.Closed s) :
    (∑ i ∈ s, X.r i)^2 = 2*X.S*(∑ k ∈ s, ∑ i ∈ s, X.d i k) := by
  have h := sum_congr (s₁ := s) rfl (fun k _ => hs.balance k)
  rw [← mul_sum,← mul_sum] at h
  exact (pow_two _).trans h.symm

end
end Eight.Stationary
