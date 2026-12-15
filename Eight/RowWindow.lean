import Eight.SevenCircle
import Eight.PoleChart

/-! Quantitative exclusion of a universal contact vertex. -/
namespace Eight.Stationary
noncomputable section
open Finset
variable {X : Stationary} {i : Site}

theorem single_excess (X : Stationary) {i x : Site} (ix : i ≠ x) :
    X.d i x ≤ X.r i - 6 := by
  obtain ⟨y,yi,yx,hy⟩ := X.second i x
  linarith only [X.pair_excess ix yi.symm yx.symm,X.contact i y hy.ne']

private theorem radius {r t p S : ℝ} (r0 : 7 ≤ r) (r1 : r ≤ 176/25) (t0 : 7 ≤ t)
    (t1 : t ≤ S-938/33) (p0 : 1 ≤ p) (p1 : p ≤ r-6)
    (b : 41 < S) (u : S < 130/3) :
    (19/10)^2 ≤ r*t/p - S ∧ r*t/p - S ≤ (393/50)^2 := by
  have hp : 0 < p := by linarith
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]
    linarith only [r0,r1,t0,p0,p1,u,mul_nonneg (sub_nonneg.mpr r0) (sub_nonneg.mpr t0),
      mul_nonneg (sub_nonneg.mpr u.le) hp.le]
  · rw [sub_le_iff_le_add,div_le_iff₀ hp]
    linarith only [t1,u,mul_nonneg (sub_nonneg.mpr r1) (show 0 ≤ t by linarith),
      mul_nonneg (show 0 ≤ (393/50:ℝ)^2 + S by linarith) (sub_nonneg.mpr p0)]

theorem Chart.row_lower {z : Site → ℂ} (h : X.Chart i z)
    (cap : ∀ x, X.r x ≤ X.S - 938/33) : 176/25 < X.r i := by
  by_contra! bad
  let s : Finset Site := univ.erase i
  have hc : s.card = 7 := by simp [s,Site]
  have ne (x) (hx : x ∈ s) : i ≠ x := (mem_erase.mp hx).1.symm
  have rad (x) (hx : x ∈ s) : 19/10 ≤ ‖z x‖ ∧ ‖z x‖ ≤ 393/50 := by
    have ix := ne x hx
    obtain ⟨l,r⟩ := radius (X.row_min _) bad (X.row_min x) (cap x) (X.floor i x ix)
      (X.single_excess ix) X.lower X.upper
    rw [← h.1 _ ix] at l r
    constructor <;> nlinarith only [l,r,norm_nonneg (z x)]
  obtain ⟨x,hx,y,hy,xy,lt⟩ := Circle.annulus s hc z rad
  have ix := ne x hx
  have iy := ne y hy
  have p : X.d i x * X.d i y ≤ 1041/1000 := by
    have e := X.pair_excess ix iy xy
    have l := X.floor i x ix
    have r := X.floor i y iy
    nlinarith only [e,bad,l,r,sq_nonneg (X.d i x - X.d i y),
      mul_nonneg (show 0 ≤ 51/25 - (X.d i x + X.d i y) by linarith)
        (show 0 ≤ 51/25 + (X.d i x + X.d i y) by linarith)]
  rw [h.2 _ _ ix iy,div_lt_iff₀ (by
    exact mul_pos (by linarith [X.floor i x ix]) (by linarith [X.floor i y iy]))] at lt
  nlinarith only [lt,p,X.row_min i,mul_nonneg (sq_nonneg (X.r i))
    (sub_nonneg.mpr (X.floor x y xy))]

end
end Eight.Stationary
