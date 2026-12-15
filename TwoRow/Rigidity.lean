import TwoRow.Census

/-! Equality forces equal column energies and the indicated local geometry. -/
namespace TwoRow
noncomputable section
open Matrix CeilingProof FramesCeiling Finset

set_option maxHeartbeats 1300000 in
theorem Bound.geometry {n k : ℕ} {A : ℝ → ℝ} {a b l m c s : ℝ}
    (h : Bound A a b l) (hm : 0 < m) (hb : 0 < b)
    (he : 2*m*((n:ℝ)*(n*a) - n*A 1) = 4*b)
    (hs : 0 < s) (ht : (n:ℝ)*s = 2) (hf : 2*m = s*s*(1-c))
    (hc : 0 ≤ c) (hc1 : c < 1) (hk : (n:ℝ)*c = 2*c*(k+1))
    (hpos : 0 < A c) (hneg : A (-1) = 0) (hz : c ≠ 0 → A (-c) = 0)
    (hz' : ∀ t, A t = 0 → t = -c ∨ t = -1)
    (hnum : (n:ℝ)*a = A 1 + k*A c)
    (F : Mat 2 n) (hp : F * Fᴴ = 1) (hg : Floor F m) : Geometry F s c k := by
  let w (i : Fin n) := wt (F 0 i) (F 1 i)
  choose p hl using fun i => sphere_of_column (F 0 i) (F 1 i)
  have bal : Balanced p w := balance hl hp
  have pairs (i j : Fin n) (hij : i ≠ j) :
      2*m ≤ w i*w j*(1-dot (p i) (p j)) := by
    unfold w
    rw [← (hl i).det (hl j)]
    exact mul_le_mul_of_nonneg_left ((floor_iff_pairs F m).mp hg i j hij) (by norm_num)
  obtain ⟨hw, ha, hpair⟩ := h.equality bal hm hb pairs he
  have hn : (n:ℝ) ≠ 0 := by intro hn; rw [hn, zero_mul] at ht; norm_num at ht
  have we (i : Fin n) : w i = s := mul_left_cancel₀ hn ((hw i).trans ht.symm)
  have hsep (i j : Fin n) (hij : i ≠ j) :
      dot (p i) (p j) = c ∨ dot (p i) (p j) = -c ∨ dot (p i) (p j) = -1 := by
    rcases hpair i j hij with h0 | h0
    · exact Or.inr (hz' _ h0)
    · left
      rw [we, we, hf] at h0
      linarith only [mul_left_cancel₀ (by positivity : s*s ≠ 0) h0]
  refine ⟨?_, p, ?_, hsep, ?_⟩
  · intro i
    rw [energy, Fin.sum_univ_two]
    exact we i
  · intro i
    rw [← we i]
    exact hl i
  · have bw : Balanced p (fun _ => s) := by rwa [show (fun _ => s) = w from (funext we).symm]
    exact census p hs hc hc1 bw hsep hk A hpos hneg hz (fun i => (ha i).trans hnum)

theorem six_rigidity (F : Mat 2 6) (hp : F * Fᴴ = 1)
    (h : 1/18 ≤ minDet F (by decide)) : Geometry F (1/3) 0 4 := by
  refine linear_bound.geometry (m := 1/18) (by norm_num) (by norm_num) (by norm_num [linear])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [linear]) (by norm_num [linear]) (by simp) ?_ (by norm_num [linear]) F hp
    (fun i => h.trans (min_le F (by decide) i))
  intro t ht
  right
  unfold linear at ht
  linarith

set_option maxHeartbeats 1200000 in
theorem twelve_rigidity (F : Mat 2 12) (hp : F * Fᴴ = 1)
    (h : (5 - Real.sqrt 5)/360 ≤ minDet F (by decide)) :
    Geometry F (1/6) (Real.sqrt 5 / 5) 5 := by
  let c := Real.sqrt 5 / 5
  have r := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hc : 0 < c := by unfold c; positivity
  have hc2 : c^2 = 1/5 := by unfold c; linarith
  have h1 : c < 1 := by nlinarith
  have h0 : 0 < (5 - Real.sqrt 5)/360 := by nlinarith
  have B := cubic_bound hc.le hc2
  refine B.geometry h0 (by norm_num) ?_ (by norm_num) (by norm_num) (by unfold c; ring)
    hc.le h1 (by push_cast; ring) (by unfold cubic; positivity) (by norm_num [cubic])
    (by simp [cubic]) ?_ ?_ F hp (fun i => h.trans (min_le F (by decide) i))
  · unfold cubic c
    push_cast
    linear_combination (2*Real.sqrt 5/375 - 2/25) * r
  · intro t ht
    simp only [cubic, mul_eq_zero, sq_eq_zero_iff] at ht
    rcases ht with e|e
    · right; linarith
    · left; linarith
  · unfold cubic
    push_cast
    linear_combination -(22+20*c)*hc2

end
end TwoRow
