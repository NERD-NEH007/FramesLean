/-
Frames36.FivePointCore: the five-point lemma of the paper, the normalized core.
Real symmetric 5 x 5, zero diagonal, off-diagonal entries d_ij >= m > 0, with a kernel vector
x = (a0, a1, -c2, -c3, -c4), a0, a1 > 0, c2, c3, c4 >= 0. Conclusion: sum_{i<j} d_ij >= 12 m.
Cases (a regrouping of the case split by r = N/P in the paper's proof; P = a0 + a1, N = c2 + c3 + c4, e = excess d - m):
  (I)   N <= P;
  (II)  N > P and min c >= N - P (then every c_k + c_l <= P);
  (III) N > P and min c = c_t < N - P (t = 2, 3, 4; rows of the other two indices).
The paper's case r >= 3/2 is covered by (II)/(III).
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

namespace Frames36

theorem min3 (x y z : ℝ) : (x ≤ y ∧ x ≤ z) ∨ (y ≤ x ∧ y ≤ z) ∨ (z ≤ x ∧ z ≤ y) := by
  rcases le_total x y with h1 | h1
  · rcases le_total x z with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h2, le_trans h2 h1⟩)
  · rcases le_total y z with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨le_trans h2 h1, h2⟩)

theorem five_point_core (m d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 a0 a1 c2 c3 c4 : ℝ)
    (hm : 0 < m) (h01 : m ≤ d01) (h02 : m ≤ d02) (h03 : m ≤ d03) (h04 : m ≤ d04) (h12 : m ≤ d12)
    (h13 : m ≤ d13) (h14 : m ≤ d14) (h23 : m ≤ d23) (h24 : m ≤ d24) (h34 : m ≤ d34)
    (ha0 : 0 < a0) (ha1 : 0 < a1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4)
    (r0 : d01 * a1 = d02 * c2 + d03 * c3 + d04 * c4)
    (r1 : d01 * a0 = d12 * c2 + d13 * c3 + d14 * c4)
    (r2 : d02 * a0 + d12 * a1 = d23 * c3 + d24 * c4)
    (r3 : d03 * a0 + d13 * a1 = d23 * c2 + d34 * c4)
    (r4 : d04 * a0 + d14 * a1 = d24 * c2 + d34 * c3) :
    12 * m ≤ d01 + d02 + d03 + d04 + d12 + d13 + d14 + d23 + d24 + d34 := by
  have hP : 0 < a0 + a1 := by linarith
  have hN : 0 < c2 + c3 + c4 := by
    rcases lt_or_ge 0 (c2 + c3 + c4) with h | h
    · exact h
    exfalso
    have e2 : c2 = 0 := by linarith
    have e3 : c3 = 0 := by linarith
    have e4 : c4 = 0 := by linarith
    have hpos := mul_pos (lt_of_lt_of_le hm h01) ha1
    rw [r0, e2, e3, e4] at hpos
    simp at hpos
  -- (iii): rows 0 and 1
  have hA : m * (2 * (c2 + c3 + c4) - (a0 + a1)) ≤ (d01 - m) * (a0 + a1) := by
    linarith [mul_nonneg (sub_nonneg.2 h02) hc2, mul_nonneg (sub_nonneg.2 h03) hc3,
      mul_nonneg (sub_nonneg.2 h04) hc4, mul_nonneg (sub_nonneg.2 h12) hc2,
      mul_nonneg (sub_nonneg.2 h13) hc3, mul_nonneg (sub_nonneg.2 h14) hc4]
  -- (iv): each of rows 2, 3, 4 is at least m P
  have hR2 : m * (a0 + a1) ≤ d23 * c3 + d24 * c4 := by
    linarith [mul_nonneg (sub_nonneg.2 h02) ha0.le, mul_nonneg (sub_nonneg.2 h12) ha1.le]
  have hR3 : m * (a0 + a1) ≤ d23 * c2 + d34 * c4 := by
    linarith [mul_nonneg (sub_nonneg.2 h03) ha0.le, mul_nonneg (sub_nonneg.2 h13) ha1.le]
  have hR4 : m * (a0 + a1) ≤ d24 * c2 + d34 * c3 := by
    linarith [mul_nonneg (sub_nonneg.2 h04) ha0.le, mul_nonneg (sub_nonneg.2 h14) ha1.le]
  -- it suffices: e01 + e23 + e24 + e34 >= 2 m (the six cross excesses are >= 0)
  suffices hmain : 2 * m ≤ (d01 - m) + ((d23 - m) + (d24 - m) + (d34 - m)) by linarith
  rcases le_or_gt (c2 + c3 + c4) (a0 + a1) with hI | hI
  · -- (I) N <= P
    have hB : m * (3 * (a0 + a1) - 2 * (c2 + c3 + c4)) ≤
        (c2 + c3 + c4) * ((d23 - m) + (d24 - m) + (d34 - m)) := by
      linarith [mul_nonneg (sub_nonneg.2 h23) hc4, mul_nonneg (sub_nonneg.2 h24) hc3,
        mul_nonneg (sub_nonneg.2 h34) hc2]
    refine le_of_mul_le_mul_left ?_ (mul_pos hP hN)
    linarith [mul_le_mul_of_nonneg_left hA hN.le, mul_le_mul_of_nonneg_left hB hP.le,
      mul_nonneg hm.le (mul_nonneg (sub_nonneg.2 hI)
        (by linarith : (0 : ℝ) ≤ 3 * (a0 + a1) - 2 * (c2 + c3 + c4)))]
  · -- N > P: by the index of the least c
    rcases min3 c2 c3 c4 with ⟨m3, m4⟩ | ⟨m2, m4⟩ | ⟨m2, m3⟩
    · -- c2 is least
      rcases le_or_gt (c2 + c3 + c4 - (a0 + a1)) c2 with hII | hIII
      · have hB : m * (3 * (a0 + a1) - 2 * (c2 + c3 + c4)) ≤
            (a0 + a1) * ((d23 - m) + (d24 - m) + (d34 - m)) := by
          linarith [mul_nonneg (sub_nonneg.2 h23) (by linarith : (0 : ℝ) ≤ a0 + a1 - (c2 + c3)),
            mul_nonneg (sub_nonneg.2 h24) (by linarith : (0 : ℝ) ≤ a0 + a1 - (c2 + c4)),
            mul_nonneg (sub_nonneg.2 h34) (by linarith : (0 : ℝ) ≤ a0 + a1 - (c3 + c4))]
        refine le_of_mul_le_mul_left ?_ hP
        linarith
      · have hB : m * (2 * (a0 + a1) - (c2 + c3 + c4) - c2) ≤
            (c2 + c3 + c4 - c2) * ((d23 - m) + (d24 - m) + (d34 - m)) := by
          linarith [mul_nonneg (sub_nonneg.2 h23) (by linarith : (0 : ℝ) ≤ c3 + c4 - c2),
            mul_nonneg (sub_nonneg.2 h24) (by linarith : (0 : ℝ) ≤ c3 + c4 - c2),
            mul_nonneg (sub_nonneg.2 h34) (by linarith : (0 : ℝ) ≤ c3 + c4)]
        refine le_of_mul_le_mul_left ?_ (mul_pos hP (by linarith : (0 : ℝ) < c3 + c4))
        linarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ c3 + c4),
          mul_le_mul_of_nonneg_left hB hP.le,
          mul_nonneg hm.le (mul_nonneg (by linarith : (0 : ℝ) ≤ c2 + c3 + c4 - (a0 + a1))
            (by linarith : (0 : ℝ) ≤ c2 + c3 + c4 - (a0 + a1) - c2))]
    · -- c3 is least
      rcases le_or_gt (c2 + c3 + c4 - (a0 + a1)) c3 with hII | hIII
      · have hB : m * (3 * (a0 + a1) - 2 * (c2 + c3 + c4)) ≤
            (a0 + a1) * ((d23 - m) + (d24 - m) + (d34 - m)) := by
          linarith [mul_nonneg (sub_nonneg.2 h23) (by linarith : (0 : ℝ) ≤ a0 + a1 - (c2 + c3)),
            mul_nonneg (sub_nonneg.2 h24) (by linarith : (0 : ℝ) ≤ a0 + a1 - (c2 + c4)),
            mul_nonneg (sub_nonneg.2 h34) (by linarith : (0 : ℝ) ≤ a0 + a1 - (c3 + c4))]
        refine le_of_mul_le_mul_left ?_ hP
        linarith
      · have hB : m * (2 * (a0 + a1) - (c2 + c3 + c4) - c3) ≤
            (c2 + c3 + c4 - c3) * ((d23 - m) + (d24 - m) + (d34 - m)) := by
          linarith [mul_nonneg (sub_nonneg.2 h23) (by linarith : (0 : ℝ) ≤ c2 + c4 - c3),
            mul_nonneg (sub_nonneg.2 h34) (by linarith : (0 : ℝ) ≤ c2 + c4 - c3),
            mul_nonneg (sub_nonneg.2 h24) (by linarith : (0 : ℝ) ≤ c2 + c4)]
        refine le_of_mul_le_mul_left ?_ (mul_pos hP (by linarith : (0 : ℝ) < c2 + c4))
        linarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ c2 + c4),
          mul_le_mul_of_nonneg_left hB hP.le,
          mul_nonneg hm.le (mul_nonneg (by linarith : (0 : ℝ) ≤ c2 + c3 + c4 - (a0 + a1))
            (by linarith : (0 : ℝ) ≤ c2 + c3 + c4 - (a0 + a1) - c3))]
    · -- c4 is least
      rcases le_or_gt (c2 + c3 + c4 - (a0 + a1)) c4 with hII | hIII
      · have hB : m * (3 * (a0 + a1) - 2 * (c2 + c3 + c4)) ≤
            (a0 + a1) * ((d23 - m) + (d24 - m) + (d34 - m)) := by
          linarith [mul_nonneg (sub_nonneg.2 h23) (by linarith : (0 : ℝ) ≤ a0 + a1 - (c2 + c3)),
            mul_nonneg (sub_nonneg.2 h24) (by linarith : (0 : ℝ) ≤ a0 + a1 - (c2 + c4)),
            mul_nonneg (sub_nonneg.2 h34) (by linarith : (0 : ℝ) ≤ a0 + a1 - (c3 + c4))]
        refine le_of_mul_le_mul_left ?_ hP
        linarith
      · have hB : m * (2 * (a0 + a1) - (c2 + c3 + c4) - c4) ≤
            (c2 + c3 + c4 - c4) * ((d23 - m) + (d24 - m) + (d34 - m)) := by
          linarith [mul_nonneg (sub_nonneg.2 h24) (by linarith : (0 : ℝ) ≤ c2 + c3 - c4),
            mul_nonneg (sub_nonneg.2 h34) (by linarith : (0 : ℝ) ≤ c2 + c3 - c4),
            mul_nonneg (sub_nonneg.2 h23) (by linarith : (0 : ℝ) ≤ c2 + c3)]
        refine le_of_mul_le_mul_left ?_ (mul_pos hP (by linarith : (0 : ℝ) < c2 + c3))
        linarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ c2 + c3),
          mul_le_mul_of_nonneg_left hB hP.le,
          mul_nonneg hm.le (mul_nonneg (by linarith : (0 : ℝ) ≤ c2 + c3 + c4 - (a0 + a1))
            (by linarith : (0 : ℝ) ≤ c2 + c3 + c4 - (a0 + a1) - c4))]

end Frames36
