import Eight.Phase
import Eight.Circle
import Eight.Restrictions

/-! A pair of poles cannot have six common neighbors. -/
namespace Eight
noncomputable section
open Finset

theorem Circle.six (s : Finset Site) (hc : s.card = 6) (z : Site → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ 1/2 ≤ (z i * star (z j)).re := by
  by_contra! h
  let t := fun i j => (z i * star (z j)).re
  let b := fun (i j : Site) => (if i = j then (9:ℝ)/4 else 0)
  let R := fun i j => b i j - Circle.poly (t i j)
  have lb (i) (hi : i ∈ s) (j) (hj : j ∈ s) : -1 ≤ t i j := by
    have e := Complex.abs_re_le_norm (z i * star (z j))
    rw [norm_mul,norm_star,hz _ hi,hz _ hj,one_mul] at e
    exact (abs_le.mp e).1
  have diag (i) (hi : i ∈ s) : t i i = 1 := by
    simp only [t,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
      hz _ hi,one_pow]
  have nn (i) (hi : i ∈ s) (j) (hj : j ∈ s) : 0 ≤ R i j := by
    by_cases ne : i = j
    · subst j; norm_num [R,b,diag _ hi,Circle.poly]
    have hl : t i j < 1/2 := h i hi j hj ne
    unfold R b
    rw [if_neg ne]
    apply sub_nonneg.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hl.le) (by linarith [lb i hi j hj])) (sq_nonneg _)
  have e (i) (hi : i ∈ s) : ∑ j ∈ s, b i j = 9/4 := by simp [b,hi]
  have rs : ∑ i ∈ s, ∑ j ∈ s, R i j = 0 := by
    apply le_antisymm _ (sum_nonneg fun i hi => sum_nonneg (nn i hi))
    simp only [R,sum_sub_distrib,sum_congr rfl e,sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat]
    unfold t
    linarith only [Circle.lower s hc z hz,sq_nonneg ‖∑ i ∈ s, z i‖]
  have neg (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      t i j ≤ (if i = j then (3:ℝ)/2 else 0) - 1/2 := by
    have ri := (sum_eq_zero_iff_of_nonneg (fun i hi => sum_nonneg (nn i hi))).mp rs i hi
    have r := (sum_eq_zero_iff_of_nonneg (nn i hi)).mp ri j hj
    by_cases ne : i = j
    · subst j; rw [diag _ hi,if_pos rfl]; norm_num
    rw [if_neg ne]
    by_contra! bad
    have ht : t i j < 1/2 := h i hi j hj ne
    have hh : Circle.poly (t i j) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ht) (by linarith))
        (sq_pos_of_pos (by linarith))
    unfold R b at r
    rw [if_neg ne] at r
    linarith
  have p := sum_le_sum (fun i hi => sum_le_sum (neg i hi))
  have q (i) (hi : i ∈ s) : (∑ j ∈ s, ((if i = j then (3:ℝ)/2 else 0) - 1/2)) =
      -3/2 := by rw [sum_sub_distrib]; simp [hi,hc]; norm_num
  rw [sum_congr rfl q,sum_const,nsmul_eq_mul,hc] at p
  have m := Circle.moment s z 1
  simp only [pow_one] at m
  unfold t at p
  simp only [Nat.cast_ofNat] at p
  linarith only [m,p,sq_nonneg ‖∑ i ∈ s, z i‖]

theorem no_six_shared (X : Stationary) (f : Family) (r : X.RowBounds)
    (eq : ∀ i j, X.d i j * opt = readSq (f i) (f j))
    (i j : Site) (ne : i ≠ j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ (1 < X.d i k ∨ 1 < X.d j k) := by
  by_contra! bad
  let s := ({i,j} : Finset Site)ᶜ
  have hc : s.card = 6 := by
    have e : ({i,j} : Finset Site).card = 2 := card_eq_two.mpr ⟨i,j,ne,rfl⟩
    unfold s
    rw [card_compl,e]
    rfl
  have pair (x) (hx : x ∈ s) : X.d i x = 1 ∧ X.d j x = 1 := by
    simp [s] at hx
    have hh := bad _ hx.1 hx.2
    exact ⟨le_antisymm hh.1 (X.floor _ _ (Ne.symm hx.1)),le_antisymm hh.2 (X.floor _ _ (Ne.symm hx.2))⟩
  let z := poles f i j
  have unit (x) (hx : x ∈ s) : ‖z x‖ = 1 := by
    have hh := phase_all f X eq i j x x
    change 2*(z x * star (z x)).re = _ at hh
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
      (pair x hx).1,(pair x hx).2,X.diag] at hh
    nlinarith [norm_nonneg (z x)]
  obtain ⟨x,hx,y,hy,xy,h⟩ := Circle.six s hc z unit
  have hh := phase_all f X eq i j x y
  rw [(pair x hx).1,(pair y hy).2,(pair y hy).1,(pair x hx).2] at hh
  have e : X.d i j = 1 := by
    unfold z at h
    linarith only [h,hh,X.floor _ _ ne,mul_le_mul_of_nonneg_left (X.floor x y xy)
      (show 0 ≤ X.d i j by linarith [X.floor _ _ ne])]
  obtain ⟨a,ha,b,hb,c,hd,ab,ac,bc⟩ := two_lt_card.mp (show 2 < s.card by omega)
  exact r.at_most_two e (pair _ ha).1 (pair _ ha).2 (pair _ hb).1 (pair _ hb).2
    (pair _ hd).1 (pair _ hd).2 ab ac bc

end
end Eight
