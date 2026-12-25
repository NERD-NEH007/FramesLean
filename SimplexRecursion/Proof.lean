import SimplexRecursion.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Proofs of the fourteen pinned theorems. The lower bounds are chains of at most three inputs. The witnesses are two tables
of rationals: `w` for `Inputs` with `Plane`, and `w'` for `Inputs` alone. They differ only at `(3, 2)` and `(7, 6)`. They were
computed as the least solutions of the inputs; what is proved here is that they meet the inputs.
-/
namespace SimplexRecursion

/-! The four hypotheses of `Inputs`, by name (helpers; `Inputs` is a conjunction). -/
theorem Inputs.one {b : ℕ → ℕ → ℝ} (h : Inputs b) : ∀ d : ℕ, d ≤ 8 → 0 ≤ b 1 d := h.1
theorem Inputs.packing {b : ℕ → ℕ → ℝ} (h : Inputs b) :
    ∀ k d : ℕ, 1 ≤ d → d ≤ 8 → 2 ≤ k → k ≤ d + 1 → ((k : ℝ) - 1) / (2 * d) ≤ b k d := h.2.1
theorem Inputs.lefmann {b : ℕ → ℕ → ℝ} (h : Inputs b) : ∀ a d : ℕ, d ≤ 8 → 2 ≤ a → 2 * a ≤ d + 1 →
    ((a : ℝ) / d + ((a : ℝ) - 1) / ((d : ℝ) - 1)) / 2 ≤ b (2 * a) d := h.2.2.1
theorem Inputs.recursion {b : ℕ → ℕ → ℝ} (h : Inputs b) :
    ∀ k l d : ℕ, d ≤ 8 → 1 ≤ l → l < k → k ≤ d + 1 → b l d + b (k - l) (d - l) ≤ b k d := h.2.2.2

end SimplexRecursion

namespace SimplexRecursion.Proof
open SimplexRecursion

/-! ### Lower bounds -/

section lower
variable {b : ℕ → ℕ → ℝ} (h : Inputs b)
include h

theorem b21 : 1 / 2 ≤ b 2 1 := by
  have := h.packing 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num); norm_num at this ⊢; linarith

/-- `b(4,3) ≥ b(2,3) + b(2,1) ≥ 1/6 + 1/2`. -/
theorem b43 : 2 / 3 ≤ b 4 3 := by
  have h1 : b 2 3 + b 2 1 ≤ b 4 3 := h.recursion 4 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := h.packing 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h2; linarith [b21 h]

/-- `b(5,4) ≥ b(3,4) + b(2,1) ≥ 1/4 + 1/2`. -/
theorem b54 : 3 / 4 ≤ b 5 4 := by
  have h1 : b 3 4 + b 2 1 ≤ b 5 4 := h.recursion 5 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := h.packing 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h2; linarith [b21 h]

/-- `b(6,5) ≥ b(4,5) + b(2,1) ≥ 13/40 + 1/2`, the first term by Lefmann with `a = 2`. -/
theorem b65 : 33 / 40 ≤ b 6 5 := by
  have h1 : b 4 5 + b 2 1 ≤ b 6 5 := h.recursion 6 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := h.lefmann 2 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h2; linarith [b21 h]

/-- `b(7,6) ≥ b(4,6) + b(3,2) ≥ 4/15 + 7/12`, by Lefmann with `a = 2` and the plane bound. -/
theorem b76 (hp : Plane b) : 17 / 20 ≤ b 7 6 := by
  have h1 : b 4 6 + b 3 2 ≤ b 7 6 := h.recursion 7 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := h.lefmann 2 6 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 7 / 12 ≤ b 3 2 := hp
  norm_num at h2; linarith

/-- `b(7,6) ≥ b(2,6) + b(5,4) ≥ 1/12 + 3/4`, without the plane bound. -/
theorem b76_plain : 5 / 6 ≤ b 7 6 := by
  have h1 : b 2 6 + b 5 4 ≤ b 7 6 := h.recursion 7 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := h.packing 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h2; linarith [b54 h]

/-- `b(8,7) ≥ b(2,7) + b(6,5) ≥ 1/14 + 33/40`. -/
theorem b87 : 251 / 280 ≤ b 8 7 := by
  have h1 : b 2 7 + b 6 5 ≤ b 8 7 := h.recursion 8 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := h.packing 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h2; linarith [b65 h]

/-- `b(9,8) ≥ b(3,8) + b(6,5) ≥ 1/8 + 33/40`. -/
theorem b98 : 19 / 20 ≤ b 9 8 := by
  have h1 : b 3 8 + b 6 5 ≤ b 9 8 := h.recursion 9 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := h.packing 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h2; linarith [b65 h]

end lower

theorem rank_four (b : ℕ → ℕ → ℝ) (h : Inputs b) : (16 / 3 : ℝ) ≤ 4 + 2 * b 4 3 := by linarith [b43 h]
theorem rank_five (b : ℕ → ℕ → ℝ) (h : Inputs b) : (13 / 2 : ℝ) ≤ 5 + 2 * b 5 4 := by linarith [b54 h]
theorem rank_six (b : ℕ → ℕ → ℝ) (h : Inputs b) : (153 / 20 : ℝ) ≤ 6 + 2 * b 6 5 := by linarith [b65 h]
theorem rank_seven (b : ℕ → ℕ → ℝ) (h : Inputs b) (hp : Plane b) : (87 / 10 : ℝ) ≤ 7 + 2 * b 7 6 := by linarith [b76 h hp]
theorem rank_seven_plain (b : ℕ → ℕ → ℝ) (h : Inputs b) : (26 / 3 : ℝ) ≤ 7 + 2 * b 7 6 := by linarith [b76_plain h]
theorem rank_eight (b : ℕ → ℕ → ℝ) (h : Inputs b) : (1371 / 140 : ℝ) ≤ 8 + 2 * b 8 7 := by linarith [b87 h]
theorem rank_nine (b : ℕ → ℕ → ℝ) (h : Inputs b) : (109 / 10 : ℝ) ≤ 9 + 2 * b 9 8 := by linarith [b98 h]

/-! ### The witnesses: `w k d`, one block per dimension `d`, `k = 1, …, d + 1` (zero elsewhere) -/

/-- The table for `Inputs` with `Plane`. -/
def w : ℕ → ℕ → ℚ
  | 2, 1 => 1 / 2
  | 2, 2 => 1 / 4 | 3, 2 => 7 / 12
  | 2, 3 => 1 / 6 | 3, 3 => 1 / 3 | 4, 3 => 2 / 3
  | 2, 4 => 1 / 8 | 3, 4 => 1 / 4 | 4, 4 => 5 / 12 | 5, 4 => 3 / 4
  | 2, 5 => 1 / 10 | 3, 5 => 1 / 5 | 4, 5 => 13 / 40 | 5, 5 => 9 / 20 | 6, 5 => 33 / 40
  | 2, 6 => 1 / 12 | 3, 6 => 1 / 6 | 4, 6 => 4 / 15 | 5, 6 => 1 / 3 | 6, 6 => 31 / 60 | 7, 6 => 17 / 20
  | 2, 7 => 1 / 14 | 3, 7 => 1 / 7 | 4, 7 => 19 / 84 | 5, 7 => 2 / 7 | 6, 7 => 111 / 280 | 7, 7 => 47 / 84 | 8, 7 => 251 / 280
  | 2, 8 => 1 / 16 | 3, 8 => 1 / 8 | 4, 8 => 11 / 56 | 5, 8 => 1 / 4 | 6, 8 => 37 / 112 | 7, 8 => 9 / 20 | 8, 8 => 103 / 168 | 9, 8 => 19 / 20
  | _, _ => 0

/-- The table for `Inputs` alone. -/
def w' : ℕ → ℕ → ℚ
  | 3, 2 => 1 / 2
  | 7, 6 => 5 / 6
  | k, d => w k d

/-- The four fields of `Inputs` for a table of rationals, as finitely many comparisons. -/
structure Meets (t : ℕ → ℕ → ℚ) : Prop where
  one : ∀ d : ℕ, d < 9 → 0 ≤ t 1 d
  packing : ∀ d : ℕ, d < 9 → ∀ k : ℕ, k < 10 → 1 ≤ d → 2 ≤ k → k ≤ d + 1 → ((k : ℚ) - 1) / (2 * d) ≤ t k d
  lefmann : ∀ d : ℕ, d < 9 → ∀ a : ℕ, a < 5 → 2 ≤ a → 2 * a ≤ d + 1 →
    ((a : ℚ) / d + ((a : ℚ) - 1) / ((d : ℚ) - 1)) / 2 ≤ t (2 * a) d
  recursion : ∀ d : ℕ, d < 9 → ∀ k : ℕ, k < 10 → ∀ l : ℕ, l < 10 → 1 ≤ l ∧ l < k ∧ k ≤ d + 1 →
    t l d + t (k - l) (d - l) ≤ t k d

theorem inputs_of_meets {t : ℕ → ℕ → ℚ} (h : Meets t) : Inputs (fun k d => (t k d : ℝ)) :=
  ⟨fun d hd => by
    have h' := (Rat.cast_le (K := ℝ)).mpr (h.one d (by omega)); push_cast at h'; exact h',
  fun k d h1 hd h2 hk => by
    have h' := (Rat.cast_le (K := ℝ)).mpr (h.packing d (by omega) k (by omega) h1 h2 hk); push_cast at h'; exact h',
  fun a d hd h2 ha => by
    have h' := (Rat.cast_le (K := ℝ)).mpr (h.lefmann d (by omega) a (by omega) h2 ha); push_cast at h'; exact h',
  fun k l d hd h1 hl hk => by
    have h' := (Rat.cast_le (K := ℝ)).mpr (h.recursion d (by omega) k (by omega) l (by omega) ⟨h1, hl, hk⟩)
    push_cast at h'; exact h'⟩

/-- `w` meets every input; each comparison is evaluated by the kernel. -/
theorem meets_w : Meets w where
  one := by decide +kernel
  packing := by decide +kernel
  lefmann := by decide +kernel
  recursion := by decide +kernel

/-- `w'` meets every input except the plane bound. -/
theorem meets_w' : Meets w' where
  one := by decide +kernel
  packing := by decide +kernel
  lefmann := by decide +kernel
  recursion := by decide +kernel

theorem inputs_w : Inputs (fun k d => (w k d : ℝ)) := inputs_of_meets meets_w
theorem inputs_w' : Inputs (fun k d => (w' k d : ℝ)) := inputs_of_meets meets_w'
theorem plane_w : Plane (fun k d => (w k d : ℝ)) := by norm_num [Plane, w]

theorem rank_four_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 4 + 2 * b 4 3 = 16 / 3 :=
  ⟨_, inputs_w, plane_w, by norm_num [w]⟩
theorem rank_five_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 5 + 2 * b 5 4 = 13 / 2 :=
  ⟨_, inputs_w, plane_w, by norm_num [w]⟩
theorem rank_six_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 6 + 2 * b 6 5 = 153 / 20 :=
  ⟨_, inputs_w, plane_w, by norm_num [w]⟩
theorem rank_seven_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 7 + 2 * b 7 6 = 87 / 10 :=
  ⟨_, inputs_w, plane_w, by norm_num [w]⟩
theorem rank_seven_plain_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ 7 + 2 * b 7 6 = 26 / 3 :=
  ⟨_, inputs_w', by norm_num [w']⟩
theorem rank_eight_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 8 + 2 * b 8 7 = 1371 / 140 :=
  ⟨_, inputs_w, plane_w, by norm_num [w]⟩
theorem rank_nine_exact : ∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 9 + 2 * b 9 8 = 109 / 10 :=
  ⟨_, inputs_w, plane_w, by norm_num [w]⟩

end SimplexRecursion.Proof
