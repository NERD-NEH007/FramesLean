import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Archimedean
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Bounds.Basic

/-!
Worst-case erasures of real Parseval frames and thin slabs.

A real `k × n` matrix `F` with `F * Fᵀ = 1` is a Parseval frame. For a set `T` of columns, `leastSq F T` is the least
squared singular value of the submatrix on `T`, that is, the least eigenvalue of the `k × k` matrix `colGram F T`
(`leastSq_isLeast_eigenvalue`). `sigma s F` is its smallest value over the sets of `s` columns, and `Sig k n s` is the
largest value of `sigma s` over all `k × n` Parseval frames (attained, `sig_attained`).

For `n` points of the unit cube of `ℝ ^ d`, `pointWidth` is the least width of a slab (the closed region between two
parallel hyperplanes) that contains `d + 1` of the points, and `w d n` is the supremum of `pointWidth`.

The main result (`strip_theorem`) compares the two problems: with `k = d + 1` and `m = ⌈n / (2 k)⌉`,

  `2 (w d n)² / (k (k + 3) n) ≤ Sig k n k ≤ 2 k² (w d m)² / n`,

the lower bound for `n ≥ k` and the upper bound for `n ≥ 2 k²`. Without any knowledge of `w`, every real `k × n`
Parseval frame has `s` columns with `leastSq F T ≤ 32 k³ s³ / n³` when `2 ≤ k ≤ s` and
`2 k s ≤ n` (`ceiling_pointwise`).

What this file does NOT contain: complex frames; a lower bound of order `s³ / n³` for sets of `s > k` columns; the
exact value of `Sig 2 n 2`; any asymptotic statement or exponent; any bound for `w d n` with `d ≥ 2`; any statement
about determinants, mean squared error or condition numbers.
-/
namespace StripErasure
open Matrix

variable {k d n : ℕ}

/-! ### Frames -/

/-- Real Parseval frames with `k` rows and `n` columns. -/
def parseval (k n : ℕ) : Set (Matrix (Fin k) (Fin n) ℝ) := {F | F * Fᵀ = 1}

/-- Column `j` of `F`. -/
def column (F : Matrix (Fin k) (Fin n) ℝ) (j : Fin n) : Fin k → ℝ := fun i => F i j

/-- The sum of `f_j f_jᵀ` over the columns in `T`. -/
def colGram (F : Matrix (Fin k) (Fin n) ℝ) (T : Finset (Fin n)) : Matrix (Fin k) (Fin k) ℝ :=
  ∑ j ∈ T, vecMulVec (column F j) (column F j)

/-- The least squared singular value of the columns in `T`: the infimum of `∑ j ∈ T, ⟨y, f_j⟩²` over unit vectors. -/
noncomputable def leastSq (F : Matrix (Fin k) (Fin n) ℝ) (T : Finset (Fin n)) : ℝ :=
  ⨅ y : {y : Fin k → ℝ // y ⬝ᵥ y = 1}, ∑ j ∈ T, (y.1 ⬝ᵥ column F j) ^ 2

/-- The least squared singular value that can remain when only `s` columns survive. -/
noncomputable def sigma (s : ℕ) (F : Matrix (Fin k) (Fin n) ℝ) : ℝ :=
  ⨅ T : {T : Finset (Fin n) // T.card = s}, leastSq F T.1

/-- The best worst case over all real Parseval frames. -/
noncomputable def Sig (k n s : ℕ) : ℝ := sSup (sigma s '' parseval k n)

/-! ### Slabs -/

/-- The least width of a slab that contains the points `q j`, `j ∈ T`. The slab with unit normal `a`, offset `b` and
width `x` is `{p | |⟨a, p⟩ + b| ≤ x / 2}`. -/
noncomputable def slabWidth (q : Fin n → Fin d → ℝ) (T : Finset (Fin n)) : ℝ :=
  sInf {x : ℝ | 0 ≤ x ∧ ∃ (a : Fin d → ℝ) (b : ℝ), a ⬝ᵥ a = 1 ∧ ∀ j ∈ T, |a ⬝ᵥ q j + b| ≤ x / 2}

/-- The least `slabWidth` over the sets of `d + 1` indices. -/
noncomputable def pointWidth (q : Fin n → Fin d → ℝ) : ℝ :=
  ⨅ T : {T : Finset (Fin n) // T.card = d + 1}, slabWidth q T.1

/-- Lists of `n` points of the unit cube of `ℝ ^ d`. -/
def cube (d n : ℕ) : Set (Fin n → Fin d → ℝ) := {q | ∀ j i, 0 ≤ q j i ∧ q j i ≤ 1}

/-- The supremum of `pointWidth` over lists of `n` points of the unit cube. -/
noncomputable def w (d n : ℕ) : ℝ := sSup (pointWidth '' cube d n)

/-! ### 1: the definitions mean what they should -/

/-- `leastSq F T` is the least eigenvalue of `colGram F T`. -/
theorem leastSq_isLeast_eigenvalue (hk : 1 ≤ k) (F : Matrix (Fin k) (Fin n) ℝ) (T : Finset (Fin n)) :
    IsLeast {μ : ℝ | ∃ y : Fin k → ℝ, y ≠ 0 ∧ colGram F T *ᵥ y = μ • y} (leastSq F T) := by sorry

theorem parseval_nonempty (hkn : k ≤ n) : (parseval k n).Nonempty := by sorry

/-- The supremum in `Sig` is a maximum. -/
theorem sig_attained (hkn : k ≤ n) (s : ℕ) : ∃ F ∈ parseval k n, sigma s F = Sig k n s := by sorry

/-- Some slab of width `slabWidth q T` contains the points. -/
theorem slabWidth_attained (hd : 1 ≤ d) (q : Fin n → Fin d → ℝ) (T : Finset (Fin n)) :
    ∃ (a : Fin d → ℝ) (b : ℝ), a ⬝ᵥ a = 1 ∧ ∀ j ∈ T, |a ⬝ᵥ q j + b| ≤ slabWidth q T / 2 := by sorry

/-- A list with a repeated point has `pointWidth` zero. -/
theorem pointWidth_eq_zero_of_repeat (hd : 1 ≤ d) (hdn : d + 1 ≤ n) (q : Fin n → Fin d → ℝ) {i j : Fin n}
    (hij : i ≠ j) (h : q i = q j) : pointWidth q = 0 := by sorry

/-- On a line the largest least gap of `n` points of `[0, 1]` is `1 / (n - 1)`. -/
theorem w_one (hn : 2 ≤ n) : w 1 n = 1 / ((n : ℝ) - 1) := by sorry

/-! ### 2: frames and slabs -/

/-- Every frame is at most as good as the best `⌈n / (2 k)⌉` points, `k = d + 1`. -/
theorem sigma_le_width (hd : 1 ≤ d) (hn : 2 * (d + 1) ^ 2 ≤ n) (F : Matrix (Fin (d + 1)) (Fin n) ℝ)
    (hF : F ∈ parseval (d + 1) n) :
    sigma (d + 1) F ≤ 2 * ((d : ℝ) + 1) ^ 2 * w d ⌈(n : ℝ) / (2 * ((d : ℝ) + 1))⌉₊ ^ 2 / n := by sorry

/-- Every list of points of the cube gives a frame, `k = d + 1`. -/
theorem exists_frame_ge_width (hd : 1 ≤ d) (hn : d + 1 ≤ n) (q : Fin n → Fin d → ℝ) (hq : q ∈ cube d n) :
    ∃ F ∈ parseval (d + 1) n,
      2 * pointWidth q ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) + 4) * n) ≤ sigma (d + 1) F := by sorry

/-- **Frames and strips.** With `k = d + 1`: the lower bound for `n ≥ k`, the upper bound for `n ≥ 2 k²`. -/
theorem strip_theorem (hd : 1 ≤ d) :
    (d + 1 ≤ n → 2 * w d n ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) + 4) * n) ≤ Sig (d + 1) n (d + 1)) ∧
      (2 * (d + 1) ^ 2 ≤ n →
        Sig (d + 1) n (d + 1) ≤ 2 * ((d : ℝ) + 1) ^ 2 * w d ⌈(n : ℝ) / (2 * ((d : ℝ) + 1))⌉₊ ^ 2 / n) := by sorry

/-! ### 3: the ceiling -/

/-- **The ceiling.** Every real `k × n` Parseval frame has `s` columns with least squared singular value at most
`32 k³ s³ / n³`, for `2 ≤ k ≤ s` and `2 k s ≤ n`. -/
theorem ceiling_pointwise {s : ℕ} (hk : 2 ≤ k) (hks : k ≤ s) (hsn : 2 * k * s ≤ n) (F : Matrix (Fin k) (Fin n) ℝ)
    (hF : F ∈ parseval k n) :
    ∃ T : Finset (Fin n), T.card = s ∧ leastSq F T ≤ 32 * (k : ℝ) ^ 3 * (s : ℝ) ^ 3 / (n : ℝ) ^ 3 := by sorry

theorem sig_le_ceiling {s : ℕ} (hk : 2 ≤ k) (hks : k ≤ s) (hsn : 2 * k * s ≤ n) :
    Sig k n s ≤ 32 * (k : ℝ) ^ 3 * (s : ℝ) ^ 3 / (n : ℝ) ^ 3 := by sorry

/-- For two rows the power `n⁻³` of the ceiling is right. -/
theorem two_rows_order (hn : 8 ≤ n) :
    1 / (5 * (n : ℝ) * ((n : ℝ) - 1) ^ 2) ≤ Sig 2 n 2 ∧ Sig 2 n 2 ≤ 2048 / (n : ℝ) ^ 3 := by sorry

/-! ### 4: a frame with exact entries -/

/-- The three equally spaced columns in the plane. -/
noncomputable def triFrame : Matrix (Fin 2) (Fin 3) ℝ :=
  !![√6 / 3, -(√6 / 6), -(√6 / 6);
     0, √2 / 2, -(√2 / 2)]

theorem triFrame_spec : triFrame ∈ parseval 2 3 ∧ sigma 2 triFrame = 1 / 3 := by sorry

end StripErasure
