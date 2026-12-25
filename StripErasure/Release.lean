import StripErasure.Compare

/-! The thirteen theorems of `StripErasure.Statement`, restated word for word and proved. Each `example` at the end ties
a released theorem to its pinned version. -/
namespace StripErasure.Release
open Matrix

variable {k d n : ℕ}

/-- `leastSq F T` is the least eigenvalue of `colGram F T`. -/
theorem leastSq_isLeast_eigenvalue (hk : 1 ≤ k) (F : Matrix (Fin k) (Fin n) ℝ) (T : Finset (Fin n)) :
    IsLeast {μ : ℝ | ∃ y : Fin k → ℝ, y ≠ 0 ∧ colGram F T *ᵥ y = μ • y} (leastSq F T) :=
  StripErasureProof.isLeast_eigenvalue hk F T

theorem parseval_nonempty (hkn : k ≤ n) : (parseval k n).Nonempty :=
  StripErasureProof.parseval_ne hkn

/-- The supremum in `Sig` is a maximum. -/
theorem sig_attained (hkn : k ≤ n) (s : ℕ) : ∃ F ∈ parseval k n, sigma s F = Sig k n s :=
  StripErasureProof.Sig_attained hkn s

/-- Some slab of width `slabWidth q T` contains the points. -/
theorem slabWidth_attained (hd : 1 ≤ d) (q : Fin n → Fin d → ℝ) (T : Finset (Fin n)) :
    ∃ (a : Fin d → ℝ) (b : ℝ), a ⬝ᵥ a = 1 ∧ ∀ j ∈ T, |a ⬝ᵥ q j + b| ≤ slabWidth q T / 2 :=
  StripErasureProof.slab_attained hd q T

/-- A list with a repeated point has `pointWidth` zero. -/
theorem pointWidth_eq_zero_of_repeat (hd : 1 ≤ d) (hdn : d + 1 ≤ n) (q : Fin n → Fin d → ℝ) {i j : Fin n}
    (hij : i ≠ j) (h : q i = q j) : pointWidth q = 0 :=
  StripErasureProof.point_eq_zero_of_repeat q hij h

/-- On a line the largest least gap of `n` points of `[0, 1]` is `1 / (n - 1)`. -/
theorem w_one (hn : 2 ≤ n) : w 1 n = 1 / ((n : ℝ) - 1) :=
  StripErasureProof.w_line hn

/-- Every frame is at most as good as the best `⌈n / (2 k)⌉` points, `k = d + 1`. -/
theorem sigma_le_width (hd : 1 ≤ d) (hn : 2 * (d + 1) ^ 2 ≤ n) (F : Matrix (Fin (d + 1)) (Fin n) ℝ)
    (hF : F ∈ parseval (d + 1) n) :
    sigma (d + 1) F ≤ 2 * ((d : ℝ) + 1) ^ 2 * w d ⌈(n : ℝ) / (2 * ((d : ℝ) + 1))⌉₊ ^ 2 / n :=
  StripErasureProof.width_bound hd hn F hF

/-- Every list of points of the cube gives a frame, `k = d + 1`. -/
theorem exists_frame_ge_width (hd : 1 ≤ d) (hn : d + 1 ≤ n) (q : Fin n → Fin d → ℝ) (hq : q ∈ cube d n) :
    ∃ F ∈ parseval (d + 1) n,
      2 * pointWidth q ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) + 4) * n) ≤ sigma (d + 1) F :=
  StripErasureProof.frame_of_points hd hn q hq

/-- **Frames and strips.** With `k = d + 1`: the lower bound for `n ≥ k`, the upper bound for `n ≥ 2 k²`. -/
theorem strip_theorem (hd : 1 ≤ d) :
    (d + 1 ≤ n → 2 * w d n ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) + 4) * n) ≤ Sig (d + 1) n (d + 1)) ∧
      (2 * (d + 1) ^ 2 ≤ n →
        Sig (d + 1) n (d + 1) ≤ 2 * ((d : ℝ) + 1) ^ 2 * w d ⌈(n : ℝ) / (2 * ((d : ℝ) + 1))⌉₊ ^ 2 / n) :=
  ⟨StripErasureProof.strip_lower hd, StripErasureProof.strip_upper hd⟩

/-- **The ceiling.** Every real `k × n` Parseval frame has `s` columns with least squared singular value at most
`32 k³ s³ / n³`, for `2 ≤ k ≤ s` and `2 k s ≤ n`. -/
theorem ceiling_pointwise {s : ℕ} (hk : 2 ≤ k) (hks : k ≤ s) (hsn : 2 * k * s ≤ n) (F : Matrix (Fin k) (Fin n) ℝ)
    (hF : F ∈ parseval k n) :
    ∃ T : Finset (Fin n), T.card = s ∧ leastSq F T ≤ 32 * (k : ℝ) ^ 3 * (s : ℝ) ^ 3 / (n : ℝ) ^ 3 :=
  StripErasureProof.ceiling hk hsn F hF

theorem sig_le_ceiling {s : ℕ} (hk : 2 ≤ k) (hks : k ≤ s) (hsn : 2 * k * s ≤ n) :
    Sig k n s ≤ 32 * (k : ℝ) ^ 3 * (s : ℝ) ^ 3 / (n : ℝ) ^ 3 :=
  StripErasureProof.Sig_ceiling hk hsn

/-- For two rows the power `n⁻³` of the ceiling is right. -/
theorem two_rows_order (hn : 8 ≤ n) :
    1 / (5 * (n : ℝ) * ((n : ℝ) - 1) ^ 2) ≤ Sig 2 n 2 ∧ Sig 2 n 2 ≤ 2048 / (n : ℝ) ^ 3 :=
  StripErasureProof.two_rows hn

theorem triFrame_spec : triFrame ∈ parseval 2 3 ∧ sigma 2 triFrame = 1 / 3 :=
  ⟨StripErasureProof.tri_parseval, StripErasureProof.tri_sigma⟩

example : type_of% @StripErasure.Release.leastSq_isLeast_eigenvalue = type_of% @StripErasure.leastSq_isLeast_eigenvalue := rfl
example : type_of% @StripErasure.Release.parseval_nonempty = type_of% @StripErasure.parseval_nonempty := rfl
example : type_of% @StripErasure.Release.sig_attained = type_of% @StripErasure.sig_attained := rfl
example : type_of% @StripErasure.Release.slabWidth_attained = type_of% @StripErasure.slabWidth_attained := rfl
example : type_of% @StripErasure.Release.pointWidth_eq_zero_of_repeat = type_of% @StripErasure.pointWidth_eq_zero_of_repeat := rfl
example : type_of% @StripErasure.Release.w_one = type_of% @StripErasure.w_one := rfl
example : type_of% @StripErasure.Release.sigma_le_width = type_of% @StripErasure.sigma_le_width := rfl
example : type_of% @StripErasure.Release.exists_frame_ge_width = type_of% @StripErasure.exists_frame_ge_width := rfl
example : type_of% @StripErasure.Release.strip_theorem = type_of% @StripErasure.strip_theorem := rfl
example : type_of% @StripErasure.Release.ceiling_pointwise = type_of% @StripErasure.ceiling_pointwise := rfl
example : type_of% @StripErasure.Release.sig_le_ceiling = type_of% @StripErasure.sig_le_ceiling := rfl
example : type_of% @StripErasure.Release.two_rows_order = type_of% @StripErasure.two_rows_order := rfl
example : type_of% @StripErasure.Release.triFrame_spec = type_of% @StripErasure.triFrame_spec := rfl

end StripErasure.Release
