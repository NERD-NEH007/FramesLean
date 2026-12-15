import TwoRow.Sphere

/-!
Finite Gram factorizations for the two centered moment inequalities.
Homogenizing the kernels before expansion makes both identities polynomial.
No result on spherical harmonics is required.
-/

namespace TwoRow
noncomputable section
private def second0 (p : Point) : ℝ :=
  2 * p.x^2 - p.y^2 - p.z^2
private def second1 (p : Point) : ℝ :=
  p.x * p.y
private def second2 (p : Point) : ℝ :=
  p.x * p.z
private def second3 (p : Point) : ℝ :=
  p.y^2 - p.z^2
private def second4 (p : Point) : ℝ :=
  p.y * p.z

set_option maxHeartbeats 8000000 in
theorem pos_second : Pos (fun u v => dot u v ^ 2 - 1/3) := by
  have e : (fun u v => dot u v ^ 2 - 1/3) = (fun u v =>
    (1/6) * (second0 u * second0 v) +
    (2) * (second1 u * second1 v) +
    (2) * (second2 u * second2 v) +
    (1/2) * (second3 u * second3 v) +
    (2) * (second4 u * second4 v)) := by
    funext u v
    calc
      _ = dot u v ^ 2 - ((u.x^2 + u.y^2 + u.z^2) * (v.x^2 + v.y^2 + v.z^2)) / 3 := by rw [u.unit, v.unit]; ring
      _ = _ := by
        unfold dot second0 second1 second2 second3 second4
        ring
  rw [e]
  have h0 := (Pos.rank second0).scale (show (0 : ℝ) ≤ 1/6 by norm_num)
  have h1 := (Pos.rank second1).scale (show (0 : ℝ) ≤ 2 by norm_num)
  have h2 := (Pos.rank second2).scale (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := (Pos.rank second3).scale (show (0 : ℝ) ≤ 1/2 by norm_num)
  have h4 := (Pos.rank second4).scale (show (0 : ℝ) ≤ 2 by norm_num)
  exact ((((h0.add h1).add h2).add h3).add h4)

private def fourth0 (p : Point) : ℝ :=
  4 * p.x^4 - 10 * p.x^2 * p.y^2 - 10 * p.x^2 * p.z^2 + p.y^4 + 2 * p.y^2 * p.z^2 + p.z^4
private def fourth1 (p : Point) : ℝ :=
  3 * p.x^3 * p.y - 2 * p.x * p.y^3 - 2 * p.x * p.y * p.z^2
private def fourth2 (p : Point) : ℝ :=
  3 * p.x^3 * p.z - 2 * p.x * p.y^2 * p.z - 2 * p.x * p.z^3
private def fourth3 (p : Point) : ℝ :=
  30 * p.x^2 * p.y^2 - 22 * p.x^2 * p.z^2 - 5 * p.y^4 - 2 * p.y^2 * p.z^2 + 3 * p.z^4
private def fourth4 (p : Point) : ℝ :=
  13 * p.x^2 * p.y * p.z - 2 * p.y^3 * p.z - 2 * p.y * p.z^3
private def fourth5 (p : Point) : ℝ :=
  104 * p.x^2 * p.z^2 - 5 * p.y^4 - 26 * p.y^2 * p.z^2 - 21 * p.z^4
private def fourth6 (p : Point) : ℝ :=
  p.x * p.y^3 - 2 * p.x * p.y * p.z^2
private def fourth7 (p : Point) : ℝ :=
  7 * p.x * p.y^2 * p.z - 2 * p.x * p.z^3
private def fourth8 (p : Point) : ℝ :=
  p.x * p.y * p.z^2
private def fourth9 (p : Point) : ℝ :=
  p.x * p.z^3
private def fourth10 (p : Point) : ℝ :=
  17 * p.y^4 - 78 * p.y^2 * p.z^2 + 9 * p.z^4
private def fourth11 (p : Point) : ℝ :=
  7 * p.y^3 * p.z - 6 * p.y * p.z^3
private def fourth12 (p : Point) : ℝ :=
  3 * p.y^2 * p.z^2 - p.z^4
private def fourth13 (p : Point) : ℝ :=
  p.y * p.z^3

set_option maxHeartbeats 8000000 in
theorem pos_fourth : Pos (fun u v => dot u v ^ 4 - 4/5 * dot u v ^ 2 + 1/15) := by
  have e : (fun u v => dot u v ^ 4 - 4/5 * dot u v ^ 2 + 1/15) = (fun u v =>
    (1/60) * (fourth0 u * fourth0 v) +
    (4/15) * (fourth1 u * fourth1 v) +
    (4/15) * (fourth2 u * fourth2 v) +
    (1/300) * (fourth3 u * fourth3 v) +
    (4/65) * (fourth4 u * fourth4 v) +
    (1/7800) * (fourth5 u * fourth5 v) +
    (4/3) * (fourth6 u * fourth6 v) +
    (4/21) * (fourth7 u * fourth7 v) +
    (4) * (fourth8 u * fourth8 v) +
    (4/7) * (fourth9 u * fourth9 v) +
    (1/1768) * (fourth10 u * fourth10 v) +
    (4/91) * (fourth11 u * fourth11 v) +
    (2/17) * (fourth12 u * fourth12 v) +
    (4/7) * (fourth13 u * fourth13 v)) := by
    funext u v
    calc
      _ = dot u v ^ 4 - 4/5 * dot u v ^ 2 * ((u.x^2 + u.y^2 + u.z^2) * (v.x^2 + v.y^2 + v.z^2)) +
        ((u.x^2 + u.y^2 + u.z^2) * (v.x^2 + v.y^2 + v.z^2)) ^ 2 / 15 := by rw [u.unit, v.unit]; ring
      _ = _ := by
        unfold dot fourth0 fourth1 fourth2 fourth3 fourth4 fourth5 fourth6 fourth7 fourth8 fourth9 fourth10 fourth11 fourth12 fourth13
        ring
  rw [e]
  have h0 := (Pos.rank fourth0).scale (show (0 : ℝ) ≤ 1/60 by norm_num)
  have h1 := (Pos.rank fourth1).scale (show (0 : ℝ) ≤ 4/15 by norm_num)
  have h2 := (Pos.rank fourth2).scale (show (0 : ℝ) ≤ 4/15 by norm_num)
  have h3 := (Pos.rank fourth3).scale (show (0 : ℝ) ≤ 1/300 by norm_num)
  have h4 := (Pos.rank fourth4).scale (show (0 : ℝ) ≤ 4/65 by norm_num)
  have h5 := (Pos.rank fourth5).scale (show (0 : ℝ) ≤ 1/7800 by norm_num)
  have h6 := (Pos.rank fourth6).scale (show (0 : ℝ) ≤ 4/3 by norm_num)
  have h7 := (Pos.rank fourth7).scale (show (0 : ℝ) ≤ 4/21 by norm_num)
  have h8 := (Pos.rank fourth8).scale (show (0 : ℝ) ≤ 4 by norm_num)
  have h9 := (Pos.rank fourth9).scale (show (0 : ℝ) ≤ 4/7 by norm_num)
  have h10 := (Pos.rank fourth10).scale (show (0 : ℝ) ≤ 1/1768 by norm_num)
  have h11 := (Pos.rank fourth11).scale (show (0 : ℝ) ≤ 4/91 by norm_num)
  have h12 := (Pos.rank fourth12).scale (show (0 : ℝ) ≤ 2/17 by norm_num)
  have h13 := (Pos.rank fourth13).scale (show (0 : ℝ) ≤ 4/7 by norm_num)
  exact (((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12).add h13)

end
end TwoRow
