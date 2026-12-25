import StripErasure.Compare

/-!
Pinned theorems whose hypotheses can be weakened. The pinned statements are unchanged; these are separate theorems.
-/
namespace StripErasure.Hypotheses
open Matrix StripErasureProof

variable {k d n : ℕ}

/-- `ceiling_pointwise` without `k ≤ s`, and with `s ≤ n` in place of `2 * k * s ≤ n`: for `n < 2 * k * s` the bound is
larger than `1`. -/
theorem ceiling_pointwise_all {s : ℕ} (hk : 2 ≤ k) (hsn : s ≤ n) (F : Matrix (Fin k) (Fin n) ℝ)
    (hF : F ∈ parseval k n) :
    ∃ T : Finset (Fin n), T.card = s ∧ leastSq F T ≤ 32 * (k : ℝ) ^ 3 * (s : ℝ) ^ 3 / (n : ℝ) ^ 3 := by
  rcases Nat.lt_or_ge n (2 * k * s) with h | h
  · obtain ⟨T, hT⟩ := exists_card_eq hsn
    refine ⟨T, hT, (least_le_one (by omega) hF T).trans ?_⟩
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h0
      · obtain rfl : s = 0 := by omega
        simp at h
      · exact h0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (n : ℝ) ≤ 2 * k * s := by exact_mod_cast h.le
    have h2 : (n : ℝ) ^ 3 ≤ (2 * k * s) ^ 3 := pow_le_pow_left₀ hn'.le h1 3
    have h3 : (0 : ℝ) ≤ (k : ℝ) ^ 3 * (s : ℝ) ^ 3 := by positivity
    rw [le_div_iff₀ (by positivity), one_mul]
    calc (n : ℝ) ^ 3 ≤ (2 * k * s) ^ 3 := h2
      _ = 8 * ((k : ℝ) ^ 3 * (s : ℝ) ^ 3) := by ring
      _ ≤ 32 * (k : ℝ) ^ 3 * (s : ℝ) ^ 3 := by linarith
  · exact ceiling hk h F hF

/-- `s ≤ n` cannot be dropped in `ceiling_pointwise_all`: there is no set of three columns among two. -/
theorem ceiling_needs_columns : ¬ ∃ T : Finset (Fin 2), T.card = 3 ∧
    leastSq (1 : Matrix (Fin 2) (Fin 2) ℝ) T ≤ 32 * ((2 : ℕ) : ℝ) ^ 3 * ((3 : ℕ) : ℝ) ^ 3 / ((2 : ℕ) : ℝ) ^ 3 := by
  rintro ⟨T, hT, -⟩
  have := Finset.card_le_univ T
  rw [hT, Fintype.card_fin] at this; omega

/-- `sig_le_ceiling` with `2 ≤ k` alone: for `n < s` the left side is the default value `0`. -/
theorem sig_le_ceiling_all {s : ℕ} (hk : 2 ≤ k) : Sig k n s ≤ 32 * (k : ℝ) ^ 3 * (s : ℝ) ^ 3 / (n : ℝ) ^ 3 := by
  refine Sig_le (by positivity) fun F hF => ?_
  rcases Nat.lt_or_ge n s with h | h
  · have : IsEmpty {T : Finset (Fin n) // T.card = s} := ⟨fun T => by
      have := Finset.card_le_univ T.1
      rw [T.2, Fintype.card_fin] at this; omega⟩
    rw [sigma, Real.iInf_of_isEmpty]; positivity
  · obtain ⟨T, hT, hl⟩ := ceiling_pointwise_all hk h F hF
    exact (sigma_le F hT).trans hl

/-- `pointWidth_eq_zero_of_repeat` without `1 ≤ d` and without `d + 1 ≤ n`. -/
theorem pointWidth_eq_zero_of_repeat_all (q : Fin n → Fin d → ℝ) {i j : Fin n} (hij : i ≠ j) (h : q i = q j) :
    pointWidth q = 0 :=
  point_eq_zero_of_repeat q hij h

/-- `w_one` for `1 ≤ n`: at `n = 1` both sides are the default value `0`. -/
theorem w_one_pos (hn : 1 ≤ n) : w 1 n = 1 / ((n : ℝ) - 1) := by
  rcases hn.eq_or_lt with rfl | hn
  · rw [Nat.cast_one, sub_self, div_zero]
    refine le_antisymm (csSup_le ((cube_nonempty 1 1).image _) ?_) (Real.sSup_nonneg ?_) <;> rintro _ ⟨q, -, rfl⟩
    · exact (point_eq_zero_of_lt (by norm_num) q).le
    · exact point_nonneg q
  · exact w_line hn

/-- `w_one` is false at `n = 0`: the left side is `0`, the right side is `-1`. -/
theorem w_one_zero_false : ¬ w 1 0 = 1 / (((0 : ℕ) : ℝ) - 1) := fun h => by
  have h1 : 0 ≤ w 1 0 := Real.sSup_nonneg (by rintro _ ⟨q, -, rfl⟩; exact point_nonneg q)
  rw [h] at h1; norm_num at h1

theorem pointWidth_dim_zero (q : Fin n → Fin 0 → ℝ) : pointWidth q = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact point_eq_zero_of_lt (by norm_num) q
  · obtain ⟨T, -, hT⟩ := point_attained hn q
    rw [← hT, slabWidth]
    convert Real.sInf_empty
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨-, a, b, ha, -⟩
    simp at ha

/-- `exists_frame_ge_width` without `1 ≤ d`: for `d = 0` the left side is `0`. -/
theorem exists_frame_ge_width_all (hn : d + 1 ≤ n) (q : Fin n → Fin d → ℝ) (hq : q ∈ cube d n) :
    ∃ F ∈ parseval (d + 1) n,
      2 * pointWidth q ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) + 4) * n) ≤ sigma (d + 1) F := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨F, hF⟩ := parseval_ne hn
    refine ⟨F, hF, ?_⟩
    rw [pointWidth_dim_zero]
    simpa using le_sigma hn F fun T _ => least_nonneg F T
  · exact frame_of_points hd hn q hq

/-- `two_rows_order` without `8 ≤ n`. For `n ≤ 1` the lower bound is the default value `0`; for `n ≤ 7` the upper bound
is at least `1`. -/
theorem two_rows_order_all : 1 / (5 * (n : ℝ) * ((n : ℝ) - 1) ^ 2) ≤ Sig 2 n 2 ∧ Sig 2 n 2 ≤ 2048 / (n : ℝ) ^ 3 := by
  rcases Nat.lt_or_ge n 8 with hn | hn
  · have h0 : 0 ≤ Sig 2 n 2 := Real.sSup_nonneg (by
      rintro _ ⟨F, -, rfl⟩; exact Real.iInf_nonneg fun T => least_nonneg F T.1)
    constructor
    · rcases Nat.lt_or_ge n 2 with h2 | h2
      · interval_cases n <;> simpa using h0
      · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast h2
        have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
        have h3 : (n : ℝ) ≠ 0 := by linarith
        have h := strip_lower (d := 1) (n := n) (le_refl 1) (by omega)
        rw [w_line h2] at h
        refine le_trans (le_of_eq ?_) h
        push_cast; field_simp; norm_num
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · refine Sig_le (by positivity) fun F hF => ?_
        have : IsEmpty {T : Finset (Fin 0) // T.card = 2} := ⟨fun T => by
          have := Finset.card_le_univ T.1
          rw [T.2, Fintype.card_fin] at this; omega⟩
        rw [sigma, Real.iInf_of_isEmpty]; positivity
      · refine (Sig_le zero_le_one fun F hF => sigma_le_one (by norm_num) hF).trans ?_
        have h1 : (n : ℝ) ≤ 7 := by exact_mod_cast (show n ≤ 7 by omega)
        have h2 : (0 : ℝ) < n := by exact_mod_cast hpos
        rw [le_div_iff₀ (by positivity), one_mul]
        calc (n : ℝ) ^ 3 ≤ 7 ^ 3 := pow_le_pow_left₀ h2.le h1 3
          _ ≤ 2048 := by norm_num
  · exact two_rows hn

end StripErasure.Hypotheses
