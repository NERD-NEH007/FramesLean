import SimplexRecursion.Statement
import SimplexRecursion.Proof

/-!
The fourteen theorems pinned in `SimplexRecursion/Statement.lean`, each restated word for word and proved from
`SimplexRecursion/Proof.lean`.
-/
namespace SimplexRecursion.Release
open SimplexRecursion

/-! ### Lower endpoints, one theorem per rank -/

theorem rank_four (b : ℕ → ℕ → ℝ) (h : Inputs b) : (16 / 3 : ℝ) ≤ 4 + 2 * b 4 3 :=
  SimplexRecursion.Proof.rank_four b h
theorem rank_five (b : ℕ → ℕ → ℝ) (h : Inputs b) : (13 / 2 : ℝ) ≤ 5 + 2 * b 5 4 :=
  SimplexRecursion.Proof.rank_five b h
theorem rank_six (b : ℕ → ℕ → ℝ) (h : Inputs b) : (153 / 20 : ℝ) ≤ 6 + 2 * b 6 5 :=
  SimplexRecursion.Proof.rank_six b h
theorem rank_seven (b : ℕ → ℕ → ℝ) (h : Inputs b) (hp : Plane b) : (87 / 10 : ℝ) ≤ 7 + 2 * b 7 6 :=
  SimplexRecursion.Proof.rank_seven b h hp
theorem rank_seven_plain (b : ℕ → ℕ → ℝ) (h : Inputs b) : (26 / 3 : ℝ) ≤ 7 + 2 * b 7 6 :=
  SimplexRecursion.Proof.rank_seven_plain b h
theorem rank_eight (b : ℕ → ℕ → ℝ) (h : Inputs b) : (1371 / 140 : ℝ) ≤ 8 + 2 * b 8 7 :=
  SimplexRecursion.Proof.rank_eight b h
theorem rank_nine (b : ℕ → ℕ → ℝ) (h : Inputs b) : (109 / 10 : ℝ) ≤ 9 + 2 * b 9 8 :=
  SimplexRecursion.Proof.rank_nine b h

/-! ### The inputs give no more: each endpoint is attained by some `b` meeting every input, the plane bound included
(rank 7 without the plane bound: attained by some `b` meeting the inputs) -/

theorem rank_four_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 4 + 2 * b 4 3 = 16 / 3 :=
  SimplexRecursion.Proof.rank_four_exact
theorem rank_five_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 5 + 2 * b 5 4 = 13 / 2 :=
  SimplexRecursion.Proof.rank_five_exact
theorem rank_six_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 6 + 2 * b 6 5 = 153 / 20 :=
  SimplexRecursion.Proof.rank_six_exact
theorem rank_seven_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 7 + 2 * b 7 6 = 87 / 10 :=
  SimplexRecursion.Proof.rank_seven_exact
theorem rank_seven_plain_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ 7 + 2 * b 7 6 = 26 / 3 :=
  SimplexRecursion.Proof.rank_seven_plain_exact
theorem rank_eight_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 8 + 2 * b 8 7 = 1371 / 140 :=
  SimplexRecursion.Proof.rank_eight_exact
theorem rank_nine_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 9 + 2 * b 9 8 = 109 / 10 :=
  SimplexRecursion.Proof.rank_nine_exact

end SimplexRecursion.Release
