import BalanceLaw.Release
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
Every hypothesis bundle of `BalanceLaw/Release.lean` is satisfied by an explicit frame, and the conclusion of the
balance law is not automatic: it fails for an explicit Parseval frame with positive least minor.
-/
namespace BalanceLaw.Nonvacuous
open Matrix BalanceLaw

variable {𝕂 : Type*} [RCLike 𝕂] {r m n : ℕ}

theorem least_of_flat {F : Matrix (Fin r) (Fin n) 𝕂} {a : ℝ} (hF : F * Fᴴ = 1) (h : ∀ c, minor F c = a) :
    0 < least F ∧ least F = a := by
  have hs := Proof.sum_minor F hF
  have hne : Nonempty (Fin r ↪o Fin n) := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    simp at hs
  have hl : least F = a := by simp only [least, h, ciInf_const]
  refine ⟨?_, hl⟩
  rw [hl]
  simp only [h, Finset.sum_const, nsmul_eq_mul] at hs
  by_contra hcon
  have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (Finset.univ : Finset (Fin r ↪o Fin n)).card)
    (not_lt.1 hcon)
  linarith

/-- A Parseval frame whose squared minors are all equal maximizes the least one over all Parseval frames. -/
theorem isLocalMaxOn_of_flat {F : Matrix (Fin r) (Fin n) 𝕂} {a : ℝ} (hF : F * Fᴴ = 1) (h : ∀ c, minor F c = a)
    {S : Set (Matrix (Fin r) (Fin n) 𝕂)} (hS : S ⊆ parseval 𝕂 r n) : IsLocalMaxOn least S F := by
  refine Filter.eventually_of_mem self_mem_nhdsWithin fun G hG => ?_
  rw [(least_of_flat hF h).2]
  have h1 := Proof.sum_minor F hF
  have h2 := Proof.sum_minor G (hS hG)
  by_contra hcon
  push Not at hcon
  have hne : (Finset.univ : Finset (Fin r ↪o Fin n)).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    simp [h0] at h1
  have := Finset.sum_lt_sum_of_nonempty hne fun c _ => (h c).trans_lt (hcon.trans_le (Proof.least_le G c))
  linarith

/-! ### One row, two columns, unbalanced: `(3/5, 4/5)` with complement `(4/5, -3/5)` -/

noncomputable def F12 : Matrix (Fin 1) (Fin 2) ℝ := !![3 / 5, 4 / 5]
noncomputable def G12 : Matrix (Fin 1) (Fin 2) ℝ := !![4 / 5, -3 / 5]

theorem F12_parseval : F12 * F12ᴴ = 1 := by
  ext i j
  fin_cases i; fin_cases j
  norm_num [F12, Matrix.mul_apply, Fin.sum_univ_two]

theorem G12_parseval : G12 * G12ᴴ = 1 := by
  ext i j
  fin_cases i; fin_cases j
  norm_num [G12, Matrix.mul_apply, Fin.sum_univ_two]

theorem F12_G12 : F12ᴴ * F12 + G12ᴴ * G12 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [F12, G12, Matrix.mul_apply]

/-- The one-column set `{i}`. -/
def pt (i : Fin 2) : Fin 1 ↪o Fin 2 := OrderEmbedding.ofStrictMono (fun _ => i) (Subsingleton.strictMono _)

theorem minor_F12 (c : Fin 1 ↪o Fin 2) : minor F12 c = if c 0 = 0 then 9 / 25 else 16 / 25 := by
  simp only [minor, Matrix.det_fin_one, Matrix.submatrix_apply, id_eq]
  generalize c 0 = i
  fin_cases i <;> norm_num [F12]

/-- Hypotheses of `oblique_idempotent` and `oblique_compl`. -/
theorem compl_hypotheses : F12 * F12ᴴ = 1 ∧ G12 * G12ᴴ = 1 ∧ F12ᴴ * F12 + G12ᴴ * G12 = 1 ∧
    Set.range (pt 1) = (Set.range (pt 0))ᶜ ∧ (F12.submatrix id (pt 0)).det ≠ 0 := by
  refine ⟨F12_parseval, G12_parseval, F12_G12, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [pt]
  · simp [pt, F12]

example : oblique F12 (pt 0) * oblique F12 (pt 0) = oblique F12 (pt 0) :=
  Release.oblique_idempotent _ _ compl_hypotheses.2.2.2.2

example : (G12.submatrix id (pt 1)).det ≠ 0 ∧ oblique G12 (pt 1) = (1 - oblique F12 (pt 0))ᴴ :=
  Release.oblique_compl _ _ F12_parseval G12_parseval F12_G12 _ _ compl_hypotheses.2.2.2.1 compl_hypotheses.2.2.2.2

/-- Hypothesis of `average_all`. -/
example : average F12 (minor F12) = F12ᴴ * F12 := Release.average_all _ F12_parseval

theorem least_F12 : least F12 = 9 / 25 := by
  apply le_antisymm
  · have := Proof.least_le F12 (pt 0)
    rwa [minor_F12, if_pos (show pt 0 0 = 0 from rfl)] at this
  · have : Nonempty (Fin 1 ↪o Fin 2) := ⟨pt 0⟩
    refine le_ciInf fun c => ?_
    rw [minor_F12]
    split_ifs <;> norm_num

/-- Balance is not automatic: this Parseval frame has positive least minor and no balancing weights. -/
theorem F12_not_balanced : F12 * F12ᴴ = 1 ∧ 0 < least F12 ∧ ¬ ∃ w, Balanced F12 w := by
  classical
  have hp : 0 < least F12 := by rw [least_F12]; norm_num
  refine ⟨F12_parseval, hp, ?_⟩
  rintro ⟨w, hb⟩
  have h := Release.leverage_eq_weight F12 w hp hb 0
  have hs : ∑ c ∈ Finset.univ.filter (fun c : Fin 1 ↪o Fin 2 => (0 : Fin 2) ∈ Set.range c), w c = 1 := by
    rw [← hb.1.2.1]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_
    by_contra hw
    have h1 := hb.1.2.2 c hw
    rw [minor_F12, least_F12] at h1
    split_ifs at h1 with h0
    · exact hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, h0⟩)
    · norm_num at h1
  rw [hs] at h
  norm_num [F12, Matrix.mul_apply] at h

/-- So `hmax` cannot be dropped: `F12` is not a local maximizer. -/
theorem F12_not_localMax : ¬ IsLocalMaxOn least (parseval ℝ 1 2) F12 := fun h =>
  F12_not_balanced.2.2 (Release.exists_balanced_of_isLocalMaxOn F12 F12_parseval F12_not_balanced.2.1 h)

/-! ### Two rows, three columns, over `ℝ`: kernel spanned by `(1, 1, 1)`, all squared minors `1/3` -/

noncomputable def F23 : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1 / √2, -1 / √2, 0; 1 / √6, 1 / √6, -2 / √6]

theorem F23_parseval : F23 * F23ᴴ = 1 := by
  have h2 : (1 / √2) * (1 / √2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num), one_mul]
  have h6 : (1 / √6) * (1 / √6) = 1 / 6 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num), one_mul]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, star_trivial]
  fin_cases i <;> fin_cases j
  · change 1 / √2 * (1 / √2) + -1 / √2 * (-1 / √2) + 0 * 0 = (1 : ℝ)
    linear_combination 2 * h2
  · change 1 / √2 * (1 / √6) + -1 / √2 * (1 / √6) + 0 * (-2 / √6) = (0 : ℝ)
    ring
  · change 1 / √6 * (1 / √2) + 1 / √6 * (-1 / √2) + -2 / √6 * 0 = (0 : ℝ)
    ring
  · change 1 / √6 * (1 / √6) + 1 / √6 * (1 / √6) + -2 / √6 * (-2 / √6) = (1 : ℝ)
    linear_combination 6 * h6

theorem minor_F23 (c : Fin 2 ↪o Fin 3) : minor F23 c = 1 / 3 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hlt : c 0 < c 1 := c.strictMono (by decide)
  simp only [minor, Matrix.det_fin_two, Matrix.submatrix_apply, id_eq, Real.norm_eq_abs, sq_abs]
  revert hlt
  generalize c 0 = i
  generalize c 1 = j
  fin_cases i <;> fin_cases j <;> intro hlt <;> first
    | exact absurd hlt (by decide)
    | (simp [F23]; ring_nf; simp [h2, h6]; norm_num)

/-- Hypotheses of `exists_balanced_of_isLocalMaxOn`. -/
theorem balance_hypotheses :
    F23 ∈ parseval ℝ 2 3 ∧ 0 < least F23 ∧ IsLocalMaxOn least (parseval ℝ 2 3) F23 :=
  ⟨F23_parseval, (least_of_flat F23_parseval minor_F23).1, isLocalMaxOn_of_flat F23_parseval minor_F23 subset_rfl⟩

/-- Hypotheses of `leverage_eq_weight`. -/
theorem leverage_hypotheses : 0 < least F23 ∧ ∃ w, Balanced F23 w :=
  ⟨balance_hypotheses.2.1, Release.exists_balanced_of_isLocalMaxOn F23 balance_hypotheses.1 balance_hypotheses.2.1
    balance_hypotheses.2.2⟩

/-! ### Two rows, three columns, over `ℂ`, all-ones vector in the row space: the Fourier rows `1, ω` -/

noncomputable def ω : ℂ := ⟨-1 / 2, √3 / 2⟩

theorem ω_mul_star : ω * star ω = 1 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [ω] <;> nlinarith

theorem ω_add_star : ω + star ω = -1 := by
  apply Complex.ext
  · simp [ω]
  · simp [ω]

noncomputable def s3 : ℂ := ((1 / √3 : ℝ) : ℂ)

theorem s3_sq : s3 * s3 = 1 / 3 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [s3, ← Complex.ofReal_mul, div_mul_div_comm, h3]
  norm_num

theorem s3_star : star s3 = s3 := Complex.conj_ofReal _

noncomputable def C23 : Matrix (Fin 2) (Fin 3) ℂ := !![s3, s3, s3; s3, s3 * ω, s3 * star ω]

theorem C23_parseval : C23 * C23ᴴ = 1 := by
  have h1 := ω_mul_star
  have h2 := ω_add_star
  have h3 := s3_sq
  have e : s3 * s3 * (star ω * ω) = 1 / 3 := by rw [mul_comm (star ω), h1, h3, mul_one]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j
  · change s3 * star s3 + s3 * star s3 + s3 * star s3 = 1
    rw [s3_star]; linear_combination 3 * h3
  · change s3 * star s3 + s3 * star (s3 * ω) + s3 * star (s3 * star ω) = 0
    rw [star_mul', star_mul', star_star, s3_star]; linear_combination s3 * s3 * h2
  · change s3 * star s3 + s3 * ω * star s3 + s3 * star ω * star s3 = 0
    rw [s3_star]; linear_combination s3 * s3 * h2
  · change s3 * star s3 + s3 * ω * star (s3 * ω) + s3 * star ω * star (s3 * star ω) = 1
    rw [star_mul', star_mul', star_star, s3_star]; linear_combination h3 + 2 * e

theorem C23_closed : C23 ∈ closedParseval ℂ 2 3 := by
  refine ⟨C23_parseval, ?_⟩
  -- the all-ones vector is `F* (√3, 0)`
  have h : (1 : Fin 3 → ℂ) = C23ᴴ *ᵥ ![3 * s3, 0] := by
    ext i
    fin_cases i <;> simp [C23, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      linear_combination (norm := skip) (-3 : ℂ) * s3_sq <;>
      (have := s3_star; simp only [Complex.star_def] at this; rw [this]; ring)
  rw [h, Matrix.mulVec_mulVec, Matrix.mul_assoc, C23_parseval, Matrix.mul_one]

theorem minor_C23 (c : Fin 2 ↪o Fin 3) : minor C23 c = 1 / 3 := by
  have h : ((minor C23 c : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
    have hm := Proof.minor_cast C23 c
    rw [show ((minor C23 c : ℝ) : ℂ) = _ from hm]
    have h1 := ω_mul_star
    have h2 := ω_add_star
    have h3 := s3_sq
    have hlt : c 0 < c 1 := c.strictMono (by decide)
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply, id_eq]
    revert hlt
    generalize c 0 = i
    generalize c 1 = j
    have hs : s3 * s3 * (s3 * s3) = 1 / 9 := by rw [h3]; norm_num
    fin_cases i <;> fin_cases j <;> intro hlt <;> first
      | exact absurd hlt (by decide)
      | (simp only [C23, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, star_sub, star_mul', star_star, s3_star, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Fin.reduceFinMk]
         push_cast
         first
          | linear_combination 3 * hs + s3 * s3 * (s3 * s3) * (h1 - h2)
          | linear_combination 3 * hs + s3 * s3 * (s3 * s3) * (4 * h1 - (ω + star ω - 1) * h2))
  exact_mod_cast h

/-- Hypotheses of `exists_closed_balance`. -/
theorem closed_hypotheses :
    C23 ∈ closedParseval ℂ 2 3 ∧ 0 < least C23 ∧ IsLocalMaxOn least (closedParseval ℂ 2 3) C23 :=
  ⟨C23_closed, (least_of_flat C23_parseval minor_C23).1,
    isLocalMaxOn_of_flat C23_parseval minor_C23 fun _ h => h.1⟩

/-- The vectors quantified over in `exists_closed_balance` are not only `0`. -/
theorem closed_vector : ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ (C23ᴴ * C23) *ᵥ v = v ∧ ∑ i, v i = 0 := by
  refine ⟨C23ᴴ *ᵥ ![0, 1], ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    have h3 := s3_sq
    simp [C23, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    rw [h0] at h3
    norm_num at h3
  · rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, C23_parseval, Matrix.mul_one]
  · have h2 := ω_add_star
    simp only [C23, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, star_mul',
      star_star, s3_star, mul_zero, mul_one, zero_add, Fin.isValue]
    linear_combination s3 * h2

end BalanceLaw.Nonvacuous
