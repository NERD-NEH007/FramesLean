import Eight.EdgeRows
import Eight.HeightSign

/-! A weighted affine complex chart centered at the weighted centroid. -/
namespace Eight
noncomputable section
open Finset Matrix FramesCeiling CeilingProof TwoRow

theorem quadratic_delete (F : Mat 2 8) (hf : F * Fᴴ = 1) (floor : Floor F opt) (i : Site) :
    weight (colsOf F i) ≤ 1 - 938/33*opt := by
  let G := F.submatrix id i.succAbove
  have fl : Floor G opt := fun c => floor (c.trans (Fin.succAboveOrderEmb i))
  have hp := opt_pos.trans_le (floor_le_mass fl (by decide))
  obtain ⟨H,hh,hn⟩ := normalize_floor G fl hp
  have h := (quad_bound (c := 4/5) (by norm_num)).frame hh (div_nonneg opt_pos.le hp.le) hn
  norm_num [quad] at h
  have hu : opt / mass G ≤ 33/938 := by linarith
  have he : mass G = 1 - weight (colsOf F i) := by
    rw [deletion_mass F hf, energy, Fin.sum_univ_two]
    rfl
  linarith only [(div_le_iff₀ hp).mp hu,he]

namespace Stationary
variable (X : Stationary)

/-- The chart records exactly the distances and radii needed below. -/
def Chart (i : Site) (z : Site → ℂ) : Prop :=
  (∀ x, i ≠ x → ‖z x‖^2 = X.r i * X.r x / X.d i x - X.S) ∧
  ∀ x y, i ≠ x → i ≠ y →
    ‖z x - z y‖^2 = X.r i ^ 2 * X.d x y / (X.d i x * X.d i y)

private theorem sq_diff (u v : ℂ) (a b : ℝ) :
    ‖(a:ℂ)*u - (b:ℂ)*v‖^2 = a^2*‖u‖^2 + b^2*‖v‖^2 - a*b*(2*(u*star v).re) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem chart_exists (f : Family) (eq : ∀ i j, X.d i j * opt = readSq (f i) (f j))
    (i : Site) : ∃ z, X.Chart i z := by
  obtain ⟨j,_,_,_,_,hj,_⟩ := X.neighbors i
  let u := poles f i j
  let c := ∑ x, u x
  let q (x) := X.r i / X.d i x
  have phase (x y) : 2*(u x * star (u y)).re =
      X.d i x*X.d j y + X.d i y*X.d j x - X.d x y :=
    phase_raw f X eq (X.contact i j hj.ne') x y
  have sq (x) : ‖u x‖^2 = X.d i x * X.d j x := by
    have t := phase x x
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,X.diag] at t
    linarith only [t]
  have center (x) : 2*(u x * star c).re =
      X.d i x*X.r j + X.r i*X.d j x - X.r x := by
    unfold c
    rw [star_sum,mul_sum,Complex.re_sum,mul_sum]
    simp only [phase,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,X.rows]
  have cm : ‖c‖^2 = X.r i * X.r j - X.S := phase_mass X u phase
  refine ⟨fun x => (q x:ℂ)*u x-c,?_,?_⟩
  · intro x ix
    have xp : 0 < X.d i x := by linarith only [X.floor i x ix]
    have t := sq_diff (u x) c (q x) 1
    rw [Complex.ofReal_one,one_mul,sq,cm,center] at t
    rw [t]
    unfold q
    field_simp
    ring
  · intro x y ix iy
    have xp : 0 < X.d i x := by linarith only [X.floor i x ix]
    have yp : 0 < X.d i y := by linarith only [X.floor i y iy]
    rw [sub_sub_sub_cancel_right,sq_diff,sq,sq,phase]
    unfold q
    field_simp
    ring

theorem pair_excess {i x y : Site} (ix : i ≠ x) (iy : i ≠ y) (xy : x ≠ y) :
    X.d i x + X.d i y ≤ X.r i - 5 := by
  let t : Finset Site := {i,x,y}
  have hc : t.card = 3 := card_eq_three.mpr ⟨i,x,y,ix,iy,xy,rfl⟩
  have h : (∑ _k ∈ tᶜ, (1:ℝ)) ≤ ∑ k ∈ tᶜ, X.d i k := by
    apply sum_le_sum
    intro k hk
    apply X.floor
    intro e
    exact mem_compl.mp hk (by simp [t,← e])
  have s := sum_add_sum_compl t (X.d i)
  have e : ∑ k ∈ t, X.d i k = X.d i x + X.d i y := by simp [t,ix,iy,xy,X.diag]
  rw [e,X.rows] at s
  rw [sum_const,nsmul_eq_mul,card_compl,hc] at h
  norm_num [Site] at h
  linarith only [s,h]

end Stationary
end
end Eight
