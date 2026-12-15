import TwoRowLower.Statement
import TwoRow.Optima

/-! The pentagonal bipyramid: a complex 2 × 7 Parseval frame with least squared minor 1/(25 + 2√5).
Bloch form: two poles of weight a = (7 − √5)/22 and five equatorial sites at the vertices of a regular pentagon, of
weight b = (15 + √5)/55. Squared minors: pole–equator (10) and adjacent equatorial (5) equal m = (25 − 2√5)/605;
pole–pole (1) is ((5 − √5)/2)·m and non-adjacent equatorial (5) is ((3 + √5)/2)·m. -/
namespace TwoRowLower
noncomputable section
open Matrix CeilingProof FramesCeiling TwoRow

set_option maxHeartbeats 4000000 in
theorem bipyramid :
    ∃ F : Mat 2 7, F * Fᴴ = 1 ∧ Floor F (1 / (25 + 2 * Real.sqrt 5)) := by
  set q := Real.sqrt 5 with hqdef
  have hq : q ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hq0 : 0 < q := Real.sqrt_pos.2 (by norm_num)
  have hq2 : 2 < q := by nlinarith
  have hq3 : q < 3 := by nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (7 - q)/22 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (15 + q)/55 := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = (q - 1)/4 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = -(q + 1)/4 := ⟨_, rfl⟩
  have e1 : 0 ≤ (5 + q)/8 := by positivity
  have e2 : 0 ≤ (5 - q)/8 := by linarith
  obtain ⟨s1, hs1⟩ : ∃ s : ℝ, s = Real.sqrt ((5 + q)/8) := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s : ℝ, s = Real.sqrt ((5 - q)/8) := ⟨_, rfl⟩
  have hs1sq : s1 ^ 2 = (5 + q)/8 := by rw [hs1]; exact Real.sq_sqrt e1
  have hs2sq : s2 ^ 2 = (5 - q)/8 := by rw [hs2]; exact Real.sq_sqrt e2
  have hs12 : s1 * s2 = q/4 := by
    have h0 : 0 ≤ s1 * s2 := by rw [hs1, hs2]; positivity
    have hsq : (s1 * s2)^2 = (q/4)^2 := by
      rw [mul_pow, hs1sq, hs2sq]; linear_combination (-5/64 : ℝ) * hq
    nlinarith [sq_nonneg (s1*s2 - q/4), sq_nonneg (s1*s2 + q/4)]
  have u1 : c1^2 + s1^2 + 0^2 = 1 := by rw [hc1, hs1sq]; linear_combination (1/16 : ℝ) * hq
  have u2 : c2^2 + s2^2 + 0^2 = 1 := by rw [hc2, hs2sq]; linear_combination (1/16 : ℝ) * hq
  have u2' : c2^2 + (-s2)^2 + 0^2 = 1 := by linear_combination u2
  have u1' : c1^2 + (-s1)^2 + 0^2 = 1 := by linear_combination u1
  let p : Fin 7 → Point :=
    ![⟨0,0,1,by norm_num⟩, ⟨0,0,-1,by norm_num⟩, ⟨1,0,0,by norm_num⟩,
      ⟨c1,s1,0,u1⟩, ⟨c2,s2,0,u2⟩, ⟨c2,-s2,0,u2'⟩, ⟨c1,-s1,0,u1'⟩]
  let w : Fin 7 → ℝ := ![a,a,b,b,b,b,b]
  have ha0 : 0 < a := by rw [ha]; linarith
  have hb0 : 0 < b := by rw [hb]; positivity
  have hw : ∀ i, 0 < w i := by intro i; fin_cases i <;> simp [w, ha0, hb0]
  have bal : Balanced p w := by
    constructor
    · simp [Fin.sum_univ_succ, w]; rw [ha, hb]; ring
    · simp [Fin.sum_univ_succ, w, p]; rw [hc1, hc2]; ring
    · simp [Fin.sum_univ_succ, w, p]
    · simp [Fin.sum_univ_succ, w, p]
  -- the floor m = (25 - 2√5)/605
  have hm : 1 / (25 + 2 * q) = (25 - 2*q)/605 := by
    field_simp
    linear_combination (4 : ℝ) * hq
  -- the four pair classes, as 2m ≤ w_i w_j (1 - dot)
  have kPP : 2 * ((25 - 2*q)/605) ≤ a * a * (1 - (-1)) := by
    rw [ha]; nlinarith
  have kPE : 2 * ((25 - 2*q)/605) ≤ a * b * (1 - 0) := by
    rw [ha, hb]; nlinarith
  have kE1 : 2 * ((25 - 2*q)/605) ≤ b * b * (1 - c1) := by
    rw [hb, hc1]; nlinarith
  have kE2 : 2 * ((25 - 2*q)/605) ≤ b * b * (1 - c2) := by
    rw [hb, hc2]; nlinarith
  have d12 : c1 * c2 + s1 * s2 = c1 := by rw [hs12, hc1, hc2]; linear_combination (-1/16 : ℝ) * hq
  have d13 : c1 * c2 - s1 * s2 = c2 := by rw [hs12, hc1, hc2]; linear_combination (-1/16 : ℝ) * hq
  have d11 : c1 * c1 - s1 * s1 = c2 := by
    have := hs1sq; rw [hc1, hc2]; nlinarith
  have d22 : c2 * c2 - s2 * s2 = c1 := by
    have := hs2sq; rw [hc1, hc2]; nlinarith
  have f3 : 2 * ((25 - 2*q)/605) ≤ b * b * (1 - (c1 * c2 + s1 * s2)) := by rw [d12]; exact kE1
  have f4 : 2 * ((25 - 2*q)/605) ≤ b * b * (1 - (c1 * c2 - s1 * s2)) := by rw [d13]; exact kE2
  have f5 : 2 * ((25 - 2*q)/605) ≤ b * b * (1 - (c1 * c1 - s1 * s1)) := by rw [d11]; exact kE2
  have f6 : 2 * ((25 - 2*q)/605) ≤ b * b * (1 - (c2 * c2 - s2 * s2)) := by rw [d22]; exact kE1
  obtain ⟨F, hF, hfl, -⟩ := of_points p w hw bal ((25 - 2*q)/605) (by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
      (simp [dot, p, w]; linarith [kPP, kPE, kE1, kE2, f3, f4, f5, f6]))
  exact ⟨F, hF, by rw [hm]; exact hfl⟩

/-- `M_C(2,7) ≥ 1/(25 + 2√5)`, attained by the pentagonal bipyramid. -/
theorem seven_lower : Statement.seven_lower := by
  obtain ⟨F, hF, hfl⟩ := bipyramid
  exact le_csSup (floors_bddAbove 2 7 (by decide)) ⟨F, hF, hfl⟩

end
end TwoRowLower
