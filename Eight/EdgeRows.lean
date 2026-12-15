import Eight.Phase
import Eight.Weighted
import Eight.Cut

/-! Every contact has combined raw row sum above fifteen. A quadratic
seven-column bound suffices for the individual ceiling. -/
namespace Eight
noncomputable section
open Finset Matrix FramesCeiling CeilingProof TwoRow

theorem row_below (F : Mat 2 8) (hf : F * Fᴴ = 1) (floor : Floor F opt) (i : Site) :
    weight (colsOf F i) < 15*opt := by
  let G := F.submatrix id i.succAbove
  have fl : Floor G opt := fun c => floor (c.trans (Fin.succAboveOrderEmb i))
  have hp := opt_pos.trans_le (floor_le_mass fl (by decide))
  obtain ⟨H,hh,hn⟩ := normalize_floor G fl hp
  have h := (quad_bound (c := 4/5) (by norm_num)).frame hh (div_nonneg opt_pos.le hp.le) hn
  norm_num [quad] at h
  have hu : opt / mass G ≤ 33/938 := by linarith
  have hu' := (div_le_iff₀ hp).mp hu
  have he : mass G = 1 - weight (colsOf F i) := by
    rw [deletion_mass F hf, energy, Fin.sum_univ_two]
    rfl
  have hl : (4-Real.sqrt 2)/112 ≤ opt := global_bounds.1
  have hs : Real.sqrt 2 < 283/200 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith

theorem phase_rows (X : Stationary) (f : Family)
    (eq : ∀ i j, X.d i j * opt = readSq (f i) (f j))
    {i j : Site} (edge : X.d i j = 1) : 15 < X.r i+X.r j := by
  by_contra! bad
  let z := poles f i j
  let T : Finset Site := {i,j}
  let s := Tᶜ
  have ne := X.distinct edge
  have card : s.card = 6 := by
    have hc : T.card = 2 := card_eq_two.mpr ⟨i,j,ne,rfl⟩
    rw [show s = Tᶜ from rfl,card_compl,hc]
    rfl
  have h := phase_raw f X eq edge
  have norm (x) : ‖z x‖^2 = X.d i x * X.d j x := by
    have d := h x x
    change 2*(z x * star (z x)).re = _ at d
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,X.diag] at d
    linarith
  have p (x) (hx : x ∈ s) : 1 ≤ X.d i x := by
    apply X.floor
    rintro rfl
    simp [s,T] at hx
  have q (x) (hx : x ∈ s) : 1 ≤ X.d j x := by
    apply X.floor
    rintro rfl
    simp [s,T] at hx
  let e := fun x => X.d i x + X.d j x - 2
  have m : ∑ x ∈ s, e x = X.r i+X.r j-14 := by
    have a := sum_compl_add_sum T (X.d i)
    have b := sum_compl_add_sum T (X.d j)
    rw [X.rows,sum_pair ne,X.diag,edge] at a
    rw [X.rows,sum_pair ne,X.diag,X.ds j i,edge] at b
    simp only [e,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card,Nat.cast_ofNat]
    unfold s
    linarith
  have w : ‖∑ x ∈ s, z x‖^2 ≤ 25/2 * ∑ x ∈ s, e x := by
    apply Circle.weighted s card (X.d i) (X.d j) z p q (fun x _ => norm x)
    · intro x _ y _ hxy
      exact (h x y).trans_le (sub_le_sub_left (X.floor x y hxy) _)
    · change ∑ x ∈ s, e x ≤ 1
      linarith
  have zi : z i = 0 := by simp [z,poles,wedge,mul_comm]
  have zj : z j = 0 := by simp [z,poles,wedge,mul_comm]
  have mass := phase_mass X z h
  have all : ∑ x ∈ s, z x = ∑ x, z x := by
    have a := sum_compl_add_sum T z
    rw [sum_pair ne,zi,zj,add_zero,add_zero] at a
    exact a
  rw [all,m,mass] at w
  linarith only [bad,w,X.upper,mul_nonneg (sub_nonneg.mpr (X.row_min i)) (sub_nonneg.mpr (X.row_min j))]

end
end Eight
