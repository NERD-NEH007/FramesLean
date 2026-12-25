import Mathlib.Data.Real.Basic

/-!
The lower endpoints of the complex rank-`r` frame window ("The least minor of optimal Parseval frames and the Heilbronn
exponent", version 1.2, 10.5281/zenodo.25546537, Corollary 4.4 and Table 1) as pure arithmetic. `b k d` stands for any
lower bound for the complex simplex exponent of `k` points in `ℂ^d`
(volume `≪ n^(-b)` is impossible to beat, in the units of the paper with `ν = 2`). The inputs are hypotheses: packing,
the complex Lefmann bound for an even number of points, and the simplex recursion; the complex plane bound `7/12` is a
separate hypothesis used only at rank 7. Only the domain `1 ≤ d ≤ 8`, `1 ≤ k ≤ d + 1` is assumed, which is all ranks
`r ≤ 9` need. The endpoint at rank `r` is `r + 2 b r (r - 1)` (the dictionary, not formalized here).
-/
namespace SimplexRecursion

/-- The inputs on the domain `d ≤ 8`, `k ≤ d + 1`: the conjunction of four hypotheses, in this order.
1. One point: exponent at least `0`.
2. Packing: `k` points in `ℂ^d` with volume `n^(-(k-1)/(2d))`.
3. The complex Lefmann bound for `2a` points: `2 b ≥ a/d + (a-1)/(d-1)`, for `4 ≤ 2a ≤ d + 1`.
4. The simplex recursion `b(k,d) ≥ b(l,d) + b(k-l,d-l)`, for `1 ≤ l < k ≤ d + 1` (so no subtraction truncates). -/
def Inputs (b : ℕ → ℕ → ℝ) : Prop :=
  (∀ d : ℕ, d ≤ 8 → 0 ≤ b 1 d) ∧
  (∀ k d : ℕ, 1 ≤ d → d ≤ 8 → 2 ≤ k → k ≤ d + 1 → ((k : ℝ) - 1) / (2 * d) ≤ b k d) ∧
  (∀ a d : ℕ, d ≤ 8 → 2 ≤ a → 2 * a ≤ d + 1 →
    ((a : ℝ) / d + ((a : ℝ) - 1) / ((d : ℝ) - 1)) / 2 ≤ b (2 * a) d) ∧
  (∀ k l d : ℕ, d ≤ 8 → 1 ≤ l → l < k → k ≤ d + 1 → b l d + b (k - l) (d - l) ≤ b k d)

/-- The complex plane bound (complex Heilbronn paper, Theorem 1.1, upper exponent `7/12`). -/
def Plane (b : ℕ → ℕ → ℝ) : Prop := 7 / 12 ≤ b 3 2

/-! ### Lower endpoints, one theorem per rank -/

theorem rank_four (b : ℕ → ℕ → ℝ) (h : Inputs b) : (16 / 3 : ℝ) ≤ 4 + 2 * b 4 3 := by sorry
theorem rank_five (b : ℕ → ℕ → ℝ) (h : Inputs b) : (13 / 2 : ℝ) ≤ 5 + 2 * b 5 4 := by sorry
theorem rank_six (b : ℕ → ℕ → ℝ) (h : Inputs b) : (153 / 20 : ℝ) ≤ 6 + 2 * b 6 5 := by sorry
theorem rank_seven (b : ℕ → ℕ → ℝ) (h : Inputs b) (hp : Plane b) : (87 / 10 : ℝ) ≤ 7 + 2 * b 7 6 := by sorry
theorem rank_seven_plain (b : ℕ → ℕ → ℝ) (h : Inputs b) : (26 / 3 : ℝ) ≤ 7 + 2 * b 7 6 := by sorry
theorem rank_eight (b : ℕ → ℕ → ℝ) (h : Inputs b) : (1371 / 140 : ℝ) ≤ 8 + 2 * b 8 7 := by sorry
theorem rank_nine (b : ℕ → ℕ → ℝ) (h : Inputs b) : (109 / 10 : ℝ) ≤ 9 + 2 * b 9 8 := by sorry

/-! ### The inputs give no more: each endpoint is attained by some `b` meeting every input, the plane bound included
(rank 7 without the plane bound: attained by some `b` meeting the inputs) -/

theorem rank_four_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 4 + 2 * b 4 3 = 16 / 3 := by sorry
theorem rank_five_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 5 + 2 * b 5 4 = 13 / 2 := by sorry
theorem rank_six_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 6 + 2 * b 6 5 = 153 / 20 := by sorry
theorem rank_seven_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 7 + 2 * b 7 6 = 87 / 10 := by sorry
theorem rank_seven_plain_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ 7 + 2 * b 7 6 = 26 / 3 := by sorry
theorem rank_eight_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 8 + 2 * b 8 7 = 1371 / 140 := by sorry
theorem rank_nine_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 9 + 2 * b 9 8 = 109 / 10 := by sorry

end SimplexRecursion
