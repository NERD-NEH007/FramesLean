import StripErasure.Compare

/-!
Checks that must be able to fail: altered versions of the pinned theorems that are false, exact values that are not the
default value `0`, and a proof that the hypotheses can be met.
-/
namespace StripErasure.Controls
open Matrix StripErasureProof

/-! ### `ceiling_pointwise` with `1 ≤ k`, at `k = s = 1`, `n = 6` -/

/-- One row of six equal entries. -/
noncomputable def flatSix : Matrix (Fin 1) (Fin 6) ℝ := Matrix.of fun _ _ => 1 / √6

theorem flatSix_parseval : flatSix ∈ parseval 1 6 := by
  have h6 : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
  change flatSix * flatSixᵀ = 1
  ext i j
  rw [Subsingleton.elim i j, Matrix.mul_apply, one_apply_eq]
  simp only [flatSix, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_mul_div_comm, h6]
  norm_num

theorem flatSix_least (T : Finset (Fin 6)) (hT : T.card = 1) : 1 / 6 ≤ leastSq flatSix T := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  refine le_least (le_refl 1) _ _ fun y hy => le_of_eq ?_
  have h1 : ∀ j, (y ⬝ᵥ column flatSix j) ^ 2 = 1 / 6 := fun j => by
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hy
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, column, flatSix,
      Matrix.of_apply, mul_pow, div_pow, h6, sq (y 0), hy]
    norm_num
  rw [quad, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, hT, one_smul]

theorem ceiling_needs_two_le : ¬ ∀ (k n s : ℕ), 1 ≤ k → k ≤ s → 2 * k * s ≤ n → ∀ F ∈ parseval k n,
    ∃ T : Finset (Fin n), T.card = s ∧ leastSq F T ≤ 32 * (k : ℝ) ^ 3 * (s : ℝ) ^ 3 / (n : ℝ) ^ 3 := by
  intro H
  obtain ⟨T, hT, h⟩ := H 1 6 1 (by norm_num) (by norm_num) (by norm_num) flatSix flatSix_parseval
  have := (flatSix_least T hT).trans h
  norm_num at this

theorem sig_ceiling_needs_two_le : ¬ ∀ (k n s : ℕ), 1 ≤ k → k ≤ s → 2 * k * s ≤ n →
    Sig k n s ≤ 32 * (k : ℝ) ^ 3 * (s : ℝ) ^ 3 / (n : ℝ) ^ 3 := by
  intro H
  have h := H 1 6 1 (by norm_num) (by norm_num) (by norm_num)
  have := ((le_sigma (by norm_num) _ flatSix_least).trans (le_Sig (le_refl 1) flatSix_parseval)).trans h
  norm_num at this

/-! ### `ceiling_pointwise` without `hF`, at `k = s = 2`, `n = 8` -/

/-- Column `j` is `(100, 100 j)`. -/
def bigFrame : Matrix (Fin 2) (Fin 8) ℝ := Matrix.of fun i j => if i = 0 then 100 else 100 * (j : ℝ)

theorem bigFrame_least (T : Finset (Fin 8)) (hT : T.card = 2) : 50 ≤ leastSq bigFrame T := by
  refine le_least (by norm_num) _ _ fun y hy => ?_
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hT
  have e : ∀ j, y ⬝ᵥ column bigFrame j = 100 * (y 0 + j * y 1) := fun j => by
    simp [dotProduct, Fin.sum_univ_two, column, bigFrame]; ring
  rw [quad, Finset.sum_pair hij, e, e]
  have hy' : y 0 * y 0 + y 1 * y 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hy
  have hi : (i : ℝ) ≤ 7 := by exact_mod_cast (show (i : ℕ) ≤ 7 by omega)
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have h1 : (1 : ℝ) ≤ ((i : ℝ) - j) ^ 2 := by
    have h : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.2 fun h => hij (Fin.ext (by exact_mod_cast h)))
    have h' : (1 : ℝ) ≤ |(i : ℝ) - j| := by exact_mod_cast h
    rw [← sq_abs]; nlinarith
  set u := y 0 + i * y 1 with hu
  set v := y 0 + j * y 1 with hv
  have h2 : y 1 * y 1 ≤ 2 * (u ^ 2 + v ^ 2) := by
    have h3 : (u - v) ^ 2 = ((i : ℝ) - j) ^ 2 * (y 1 * y 1) := by rw [hu, hv]; ring
    nlinarith [sq_nonneg (u + v), mul_le_mul_of_nonneg_right h1 (mul_self_nonneg (y 1))]
  have h4 : y 0 * y 0 ≤ 2 * u ^ 2 + 98 * (y 1 * y 1) := by
    have h5 : y 0 = u - i * y 1 := by rw [hu]; ring
    have h6 : (i : ℝ) ^ 2 * (y 1 * y 1) ≤ 49 * (y 1 * y 1) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (mul_self_nonneg _)
    have h7 : y 0 * y 0 = (u - i * y 1) ^ 2 := by rw [← h5]; ring
    nlinarith [sq_nonneg (u + i * y 1)]
  nlinarith [sq_nonneg u, sq_nonneg v]

theorem ceiling_needs_parseval : ¬ ∀ (k n s : ℕ), 2 ≤ k → k ≤ s → 2 * k * s ≤ n → ∀ F : Matrix (Fin k) (Fin n) ℝ,
    ∃ T : Finset (Fin n), T.card = s ∧ leastSq F T ≤ 32 * (k : ℝ) ^ 3 * (s : ℝ) ^ 3 / (n : ℝ) ^ 3 := by
  intro H
  obtain ⟨T, hT, h⟩ := H 2 8 2 (by norm_num) (by norm_num) (by norm_num) bigFrame
  have := (bigFrame_least T hT).trans h
  norm_num at this

/-! ### `sigma_le_width` without `hn` and without `hd` -/

theorem one_sigma : sigma 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ parseval 2 2 := by change _ * _ = _; simp
  refine le_antisymm (sigma_le_one (by norm_num) h1)
    (le_sigma (le_refl 2) _ fun T hT => le_least (by norm_num) _ _ fun y hy => ?_)
  rw [(Finset.card_eq_iff_eq_univ T).1 (by simpa using hT), quad_univ_parseval h1, hy]

theorem w_one_one : w 1 1 = 0 := by
  refine le_antisymm (csSup_le ((cube_nonempty 1 1).image _) ?_) (Real.sSup_nonneg ?_) <;> rintro _ ⟨q, -, rfl⟩
  · exact (point_eq_zero_of_lt (by norm_num) q).le
  · exact point_nonneg q

theorem width_needs_hn : ¬ ∀ (d n : ℕ), 1 ≤ d → ∀ F ∈ parseval (d + 1) n,
    sigma (d + 1) F ≤ 2 * ((d : ℝ) + 1) ^ 2 * w d ⌈(n : ℝ) / (2 * ((d : ℝ) + 1))⌉₊ ^ 2 / n := by
  intro H
  have h := H 1 2 (le_refl 1) (1 : Matrix (Fin 2) (Fin 2) ℝ) (by change _ * _ = _; simp)
  have hc : ⌈((2 : ℕ) : ℝ) / (2 * (((1 : ℕ) : ℝ) + 1))⌉₊ = 1 := by
    rw [Nat.ceil_eq_iff one_ne_zero]; norm_num
  rw [hc, w_one_one] at h
  have h' : sigma 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 0 := by simpa using h
  rw [one_sigma] at h'
  norm_num at h'

theorem w_zero (n : ℕ) : w 0 n = 0 := by
  have h : ∀ q : Fin n → Fin 0 → ℝ, pointWidth q = 0 := fun q => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact point_eq_zero_of_lt (by norm_num) q
    · obtain ⟨T, -, hT⟩ := point_attained hn q
      rw [← hT, slabWidth]
      convert Real.sInf_empty
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro x ⟨-, a, b, ha, -⟩
      simp at ha
  refine le_antisymm (csSup_le ((cube_nonempty 0 n).image _) ?_) (Real.sSup_nonneg ?_) <;> rintro _ ⟨q, -, rfl⟩
  · exact (h q).le
  · exact (h q).ge

theorem width_needs_hd : ¬ ∀ (d n : ℕ), 2 * (d + 1) ^ 2 ≤ n → ∀ F ∈ parseval (d + 1) n,
    sigma (d + 1) F ≤ 2 * ((d : ℝ) + 1) ^ 2 * w d ⌈(n : ℝ) / (2 * ((d : ℝ) + 1))⌉₊ ^ 2 / n := by
  intro H
  have h := H 0 6 (by norm_num) flatSix flatSix_parseval
  rw [w_zero] at h
  have := (le_sigma (by norm_num) _ flatSix_least).trans h
  norm_num at this

/-! ### A Parseval frame with a zero column -/

/-- The columns `(1, 0)`, `(0, 1)`, `(0, 0)`. -/
def zeroColumn : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0]

theorem zeroColumn_parseval : zeroColumn ∈ parseval 2 3 := by
  change zeroColumn * zeroColumnᵀ = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zeroColumn, Matrix.mul_apply, Fin.sum_univ_three]

theorem zeroColumn_column : column zeroColumn 2 = 0 := by
  ext i
  fin_cases i <;> simp [zeroColumn, column]

theorem zeroColumn_least : leastSq zeroColumn Finset.univ = 1 :=
  le_antisymm (least_le_one (by norm_num) zeroColumn_parseval _)
    (le_least (by norm_num) _ _ fun y hy => by rw [quad_univ_parseval zeroColumn_parseval, hy])

/-! ### Exact values -/

theorem triFrame_ne_half : sigma 2 triFrame ≠ 1 / 2 := by rw [tri_sigma]; norm_num

/-- The points `0` and `1` of the line. -/
def endPoints : Fin 2 → Fin 1 → ℝ := fun j _ => (j : ℕ)

theorem endPoints_cube : endPoints ∈ cube 1 2 := fun j _ =>
  ⟨by simp only [endPoints]; positivity, by simp only [endPoints]; exact_mod_cast (show (j : ℕ) ≤ 1 by omega)⟩

theorem endPoints_width : pointWidth endPoints = 1 := by
  refine le_antisymm (point_le_one (le_refl 1) endPoints_cube) (le_point (le_refl 2) _ fun T hT => ?_)
  rw [(Finset.card_eq_iff_eq_univ T).1 (by simpa using hT), show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  exact le_trans (by simp [endPoints]) (le_slab_pair endPoints 0 1)

/-! ### Other hypotheses that carry weight -/

/-- The points `0` and `100` of the line, outside the cube. -/
def farPoints : Fin 2 → Fin 1 → ℝ := fun j _ => 100 * (j : ℕ)

theorem farPoints_width : 100 ≤ pointWidth farPoints := by
  refine le_point (le_refl 2) _ fun T hT => ?_
  rw [(Finset.card_eq_iff_eq_univ T).1 (by simpa using hT), show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  exact le_trans (by simp [farPoints]) (le_slab_pair farPoints 0 1)

/-- `exists_frame_ge_width` without the cube. -/
theorem frame_needs_cube : ¬ ∀ (d n : ℕ), 1 ≤ d → d + 1 ≤ n → ∀ q : Fin n → Fin d → ℝ, ∃ F ∈ parseval (d + 1) n,
    2 * pointWidth q ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) + 4) * n) ≤ sigma (d + 1) F := by
  intro H
  obtain ⟨F, hF, h⟩ := H 1 2 (le_refl 1) (le_refl 2) farPoints
  have h1 := h.trans (sigma_le_one (by norm_num) hF)
  have h2 := farPoints_width
  rw [div_le_one (by positivity)] at h1
  push_cast at h1
  nlinarith

theorem eigenvalue_needs_one_le : ¬ ∀ (k n : ℕ) (F : Matrix (Fin k) (Fin n) ℝ) (T : Finset (Fin n)),
    IsLeast {μ : ℝ | ∃ y : Fin k → ℝ, y ≠ 0 ∧ colGram F T *ᵥ y = μ • y} (leastSq F T) := by
  intro H
  obtain ⟨⟨y, hy, -⟩, -⟩ := H 0 0 0 ∅
  exact hy (Subsingleton.elim _ _)

theorem slab_needs_one_le : ¬ ∀ (d n : ℕ) (q : Fin n → Fin d → ℝ) (T : Finset (Fin n)),
    ∃ (a : Fin d → ℝ) (b : ℝ), a ⬝ᵥ a = 1 ∧ ∀ j ∈ T, |a ⬝ᵥ q j + b| ≤ slabWidth q T / 2 := by
  intro H
  obtain ⟨a, b, ha, -⟩ := H 0 0 (fun _ _ => 0) ∅
  simp at ha

theorem no_two_by_one : ¬ (parseval 2 1).Nonempty := by
  rintro ⟨F, hF⟩
  have hF' : F * Fᵀ = 1 := hF
  have h : ∀ i j, F i 0 * F j 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun i j => by
    rw [← hF', Matrix.mul_apply]; simp
  have h00 := h 0 0
  have h11 := h 1 1
  have h01 := h 0 1
  rw [one_apply_eq] at h00 h11
  rw [one_apply_ne (by decide)] at h01
  rcases mul_eq_zero.1 h01 with h2 | h2
  · rw [h2] at h00; norm_num at h00
  · rw [h2] at h11; norm_num at h11

/-! ### The hypotheses can be met -/

theorem parseval_two_eight : (parseval 2 8).Nonempty := parseval_ne (by norm_num)

theorem ceiling_hypotheses : 2 ≤ 2 ∧ 2 ≤ 2 ∧ 2 * 2 * 2 ≤ 8 := by norm_num

theorem width_hypotheses : 1 ≤ 1 ∧ 2 * (1 + 1) ^ 2 ≤ 8 ∧ (parseval (1 + 1) 8).Nonempty :=
  ⟨le_refl 1, by norm_num, parseval_ne (by norm_num)⟩

theorem cube_one_two : (cube 1 2).Nonempty := cube_nonempty 1 2

theorem cube_two_three : (cube 2 3).Nonempty := cube_nonempty 2 3

end StripErasure.Controls
