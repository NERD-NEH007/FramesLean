import CenteredCodimTwo.Proof

/-!
Checks that must be able to fail: each altered statement is proved false, and the hypotheses of `least_le_gapBound` are
shown to be satisfiable.
-/
namespace CenteredCodimTwoControls
open Matrix
open CenteredCodimTwo (minor least parseval centered IsSpacing value equalProj gapBound threeFrame fourFrame)
open CenteredCodimTwoProof (mem_centered isSpacing_iff)

/-! ### Centering in `least_le_value` -/

/-- Columns `(1,0)/√2, (0,1)/√2, (1,1)/2, (1,-1)/2`: a Parseval frame that is not centered. -/
noncomputable def crossFrame : Matrix (Fin 2) (Fin 4) ℝ := !![√2 / 2, 0, 1 / 2, 1 / 2; 0, √2 / 2, 1 / 2, -(1 / 2)]

theorem sqrt_two : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)

theorem crossFrame_parseval : crossFrame ∈ parseval ℝ 2 (2 + 2) := by
  have h := sqrt_two
  change crossFrame * crossFrameᴴ = 1
  ext a b
  rw [Matrix.mul_apply]
  fin_cases a <;> fin_cases b <;> simp [crossFrame, Fin.sum_univ_succ]
  · linear_combination (1 / 4) * h
  · linear_combination (1 / 4) * h

theorem crossFrame_least : least crossFrame = 1 / 8 := by
  have h := sqrt_two
  have hm : ∀ c : Fin 2 ↪o Fin 4, minor crossFrame c =
      (crossFrame 0 (c 0) * crossFrame 1 (c 1) - crossFrame 0 (c 1) * crossFrame 1 (c 0)) ^ 2 := fun c => by
    rw [minor, Real.norm_eq_abs, sq_abs, Matrix.det_fin_two]
    rfl
  have hall : ∀ a b : Fin 4, a < b →
      1 / 8 ≤ (crossFrame 0 a * crossFrame 1 b - crossFrame 0 b * crossFrame 1 a) ^ 2 := fun a b hab => by
    fin_cases a <;> fin_cases b <;> first | (exfalso; revert hab; decide) | (simp [crossFrame]; nlinarith [h])
  let c0 : Fin 2 ↪o Fin 4 := OrderEmbedding.ofStrictMono ![0, 2] (by decide)
  have : Nonempty (Fin 2 ↪o Fin 4) := ⟨c0⟩
  refine le_antisymm ?_ (le_ciInf fun c => ?_)
  · refine (ciInf_le (Set.finite_range _).bddBelow c0).trans (le_of_eq ?_)
    rw [hm]
    change (crossFrame 0 0 * crossFrame 1 2 - crossFrame 0 2 * crossFrame 1 0) ^ 2 = 1 / 8
    simp [crossFrame]
    linear_combination (1 / 16) * h
  · rw [hm]
    exact hall _ _ (c.strictMono (by decide))

theorem crossFrame_above : value 2 < least crossFrame := by
  rw [crossFrame_least, CenteredCodimTwoProof.value_two]
  norm_num

/-- `least_le_value` for all Parseval frames is false. -/
theorem centering_needed :
    ¬ ∀ (r : ℕ) (F : Matrix (Fin r) (Fin (r + 2)) ℝ), F ∈ parseval ℝ r (r + 2) → least F ≤ value r := fun h =>
  absurd (h 2 crossFrame crossFrame_parseval) (not_le.mpr crossFrame_above)

/-! ### The constant -/

theorem eleven_fails : ¬ IsGreatest (least '' centered 1) (11 / ((((1 : ℕ) : ℝ) + 2) ^ 2 * ((((1 : ℕ) : ℝ) + 2) ^ 2 - 1))) :=
  fun h => by
    have h1 := h.2 ⟨threeFrame, CenteredCodimTwoProof.threeFrame_spec.1, rfl⟩
    rw [CenteredCodimTwoProof.threeFrame_spec.2.1] at h1
    norm_num at h1

/-- `isGreatest_value` with `11` in place of `12` is false. -/
theorem value_not_eleven :
    ¬ ∀ r : ℕ, IsGreatest (least '' centered r) (11 / (((r : ℝ) + 2) ^ 2 * (((r : ℝ) + 2) ^ 2 - 1))) := fun h =>
  eleven_fails (h 1)

/-! ### The spacing vector of `threeFrame` and the least gap -/

/-- `(-1, 0, 1) / √2`. -/
noncomputable def threeVec : Fin 3 → ℝ := ![-(√2 / 2), 0, √2 / 2]

theorem threeFrame_spacing : IsSpacing threeFrame threeVec := by
  have h := sqrt_two
  refine (isSpacing_iff (r := 1) threeFrame threeVec).mpr ⟨CenteredCodimTwoProof.threeFrame_spec.1, ?_, ?_, fun a => ?_⟩
  · simp [threeVec, Fin.sum_univ_succ]
  · simp [threeVec, Fin.sum_univ_succ]
    linear_combination (1 / 2) * h
  · fin_cases a
    simp [threeVec, threeFrame, Fin.sum_univ_succ]

theorem threeVec_gaps : ∀ i : Fin 2, threeVec i.succ - threeVec i.castSucc = √2 / 2 := fun i => by
  fin_cases i <;> simp [threeVec]

theorem gapBound_one_two : gapBound 1 0 2 = 1 / 14 := by
  simp only [gapBound]
  norm_num

/-- `least_le_gapBound` without `hatt` is false. -/
theorem gapBound_needs_hatt :
    ¬ ∀ (r : ℕ) (F : Matrix (Fin r) (Fin (r + 2)) ℝ), F ∈ centered r → ∀ t : Fin (r + 2) → ℝ, IsSpacing F t →
      ∀ h R : ℝ, 0 < h → (∀ i : Fin (r + 1), h ≤ t i.succ - t i.castSucc) →
        ∀ k : Fin (r + 1), t k.succ - t k.castSucc = R * h → least F ≤ gapBound r k R := fun H => by
  have h2 : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h1 := H 1 threeFrame CenteredCodimTwoProof.threeFrame_spec.1 threeVec threeFrame_spacing (√2 / 4) 2 (by positivity)
    (fun i => by rw [threeVec_gaps i]; linarith) 0 (by rw [threeVec_gaps 0]; ring)
  rw [CenteredCodimTwoProof.threeFrame_spec.2.1, gapBound_one_two] at h1
  norm_num at h1

/-! ### No rows -/

theorem least_no_rows (F : Matrix (Fin 0) (Fin (0 + 2)) ℝ) : least F = 1 := by
  obtain ⟨c0, -⟩ := CenteredCodimTwoProof.exists_emb (r := 0) (i := 0) (j := 1) (by decide)
  have : Nonempty (Fin 0 ↪o Fin (0 + 2)) := ⟨c0⟩
  have h : ∀ c : Fin 0 ↪o Fin (0 + 2), minor F c = 1 := fun c => by simp [minor]
  simp only [least, h, ciInf_const]

theorem gapBound_no_rows : gapBound 0 0 2 = 1 / 4 := by
  simp only [gapBound]
  norm_num

/-- `gapBound_attained` without `hr` is false. -/
theorem attained_needs_hr :
    ¬ ∀ (r : ℕ) (k : Fin (r + 1)) (R : ℝ), 1 ≤ R → ∃ F ∈ centered r, ∃ (t : Fin (r + 2) → ℝ) (h : ℝ),
      IsSpacing F t ∧ 0 < h ∧ (∀ i : Fin (r + 1), i ≠ k → t i.succ - t i.castSucc = h) ∧
        t k.succ - t k.castSucc = R * h ∧ least F = gapBound r k R := fun H => by
  obtain ⟨F, -, t, h, -, -, -, -, hL⟩ := H 0 0 2 (by norm_num)
  rw [least_no_rows, gapBound_no_rows] at hL
  norm_num at hL

/-! ### The permutation in the equality case -/

/-- `threeFrame` with its first two columns exchanged: `(-2, 1, 1) / √6`. -/
noncomputable def swapFrame : Matrix (Fin 1) (Fin (1 + 2)) ℝ := threeFrame.submatrix id (Equiv.swap 0 1)

theorem swapFrame_centered : swapFrame ∈ centered 1 := by
  obtain ⟨h, h0⟩ := mem_centered.mp CenteredCodimTwoProof.threeFrame_spec.1
  exact mem_centered.mpr ⟨fun a b => (Equiv.sum_comp (Equiv.swap (0 : Fin (1 + 2)) 1)
    fun k => threeFrame a k * threeFrame b k).trans (h a b),
    fun a => (Equiv.sum_comp (Equiv.swap (0 : Fin (1 + 2)) 1) (threeFrame a)).trans (h0 a)⟩

theorem swapFrame_gram : swapFrameᴴ * swapFrame = (equalProj 1).submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) := by
  rw [← CenteredCodimTwoProof.threeFrame_gram]
  rfl

theorem swapFrame_least : least swapFrame = 1 / 6 :=
  ((CenteredCodimTwoProof.least_eq_value_iff _ swapFrame_centered).mpr ⟨_, swapFrame_gram⟩).trans
    CenteredCodimTwoProof.value_one

theorem swapFrame_ne : swapFrameᴴ * swapFrame ≠ equalProj 1 := fun h => by
  have h0 := congrFun (congrFun h 0) 0
  rw [swapFrame_gram, Matrix.submatrix_apply, Equiv.swap_apply_left] at h0
  simp only [equalProj, Matrix.of_apply] at h0
  norm_num at h0

/-- `least_eq_value_iff` without the permutation is false. -/
theorem perm_needed :
    ¬ ∀ (r : ℕ) (F : Matrix (Fin r) (Fin (r + 2)) ℝ), F ∈ centered r →
      (least F = value r ↔ Fᴴ * F = equalProj r) := fun H =>
  swapFrame_ne ((H 1 swapFrame swapFrame_centered).mp (swapFrame_least.trans CenteredCodimTwoProof.value_one.symm))

/-! ### The four-column frame -/

/-- `fourFrame_spec` with `1/8` is false. -/
theorem fourFrame_not_eighth : ¬ (fourFrame ∈ centered 2 ∧ least fourFrame = 1 / 8 ∧ value 2 = 1 / 8) := fun h => by
  have h1 := h.2.1
  rw [CenteredCodimTwoProof.fourFrame_spec.2.1] at h1
  norm_num at h1

theorem fourFrame_least_ne : least fourFrame ≠ 1 / 8 := fun h1 => by
  rw [CenteredCodimTwoProof.fourFrame_spec.2.1] at h1
  norm_num at h1

/-! ### The hypotheses of `least_le_gapBound` can be met -/

/-- `threeFrame`, `t = (-1, 0, 1) / √2`, `h = 1 / √2`, `R = 1`, `k = 0`. -/
theorem satisfiable_equal :
    threeFrame ∈ centered 1 ∧ IsSpacing threeFrame threeVec ∧ 0 < 1 / √(2 : ℝ) ∧
      (∀ i : Fin (1 + 1), 1 / √(2 : ℝ) ≤ threeVec i.succ - threeVec i.castSucc) ∧
        (∃ i : Fin (1 + 1), threeVec i.succ - threeVec i.castSucc = 1 / √(2 : ℝ)) ∧
          threeVec (0 : Fin (1 + 1)).succ - threeVec (0 : Fin (1 + 1)).castSucc = 1 * (1 / √(2 : ℝ)) := by
  have h2 : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have e : 1 / √(2 : ℝ) = √2 / 2 := by
    rw [div_eq_div_iff h2.ne' two_ne_zero]
    linarith [sqrt_two]
  rw [e]
  exact ⟨CenteredCodimTwoProof.threeFrame_spec.1, threeFrame_spacing, by positivity, fun i => (threeVec_gaps i).ge,
    ⟨0, threeVec_gaps 0⟩, (threeVec_gaps 0).trans (one_mul _).symm⟩

/-- `(1, -3, 2) / √14`. -/
noncomputable def gapFrame : Matrix (Fin 1) (Fin (1 + 2)) ℝ := !![√14 / 14, -(3 * √14 / 14), √14 / 7]

/-- `(-5, 1, 4) / √42`. -/
noncomputable def gapVec : Fin (1 + 2) → ℝ := ![-(5 * √42 / 42), √42 / 42, 2 * √42 / 21]

theorem gapFrame_centered : gapFrame ∈ centered 1 := by
  have h : √(14 : ℝ) * √14 = 14 := Real.mul_self_sqrt (by norm_num)
  refine mem_centered.mpr ⟨fun a b => ?_, fun a => ?_⟩
  · fin_cases a; fin_cases b
    simp [gapFrame, Fin.sum_univ_succ]
    linear_combination (1 / 14) * h
  · fin_cases a
    simp [gapFrame, Fin.sum_univ_succ]
    ring

theorem gapFrame_spacing : IsSpacing gapFrame gapVec := by
  have h : √(42 : ℝ) * √42 = 42 := Real.mul_self_sqrt (by norm_num)
  refine (isSpacing_iff gapFrame gapVec).mpr ⟨gapFrame_centered, ?_, ?_, fun a => ?_⟩
  · simp [gapVec, Fin.sum_univ_succ]
    ring
  · simp [gapVec, Fin.sum_univ_succ]
    linear_combination (1 / 42) * h
  · fin_cases a
    simp [gapFrame, gapVec, Fin.sum_univ_succ]
    ring

/-- `gapFrame`, `gapVec`, `h = √42 / 14`, `R = 2`, `k = 0`; the gaps are `2 h` and `h`. -/
theorem satisfiable_enlarged :
    gapFrame ∈ centered 1 ∧ IsSpacing gapFrame gapVec ∧ 0 < √(42 : ℝ) / 14 ∧
      (∀ i : Fin (1 + 1), √(42 : ℝ) / 14 ≤ gapVec i.succ - gapVec i.castSucc) ∧
        (∃ i : Fin (1 + 1), gapVec i.succ - gapVec i.castSucc = √(42 : ℝ) / 14) ∧
          gapVec (0 : Fin (1 + 1)).succ - gapVec (0 : Fin (1 + 1)).castSucc = 2 * (√(42 : ℝ) / 14) := by
  have h2 : 0 < √(42 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have g0 : gapVec (0 : Fin (1 + 1)).succ - gapVec (0 : Fin (1 + 1)).castSucc = 2 * (√(42 : ℝ) / 14) := by
    simp [gapVec]
    ring
  have g1 : gapVec (1 : Fin (1 + 1)).succ - gapVec (1 : Fin (1 + 1)).castSucc = √(42 : ℝ) / 14 := by
    simp [gapVec]
    ring
  refine ⟨gapFrame_centered, gapFrame_spacing, by positivity, fun i => ?_, ⟨1, g1⟩, g0⟩
  fin_cases i
  · exact (by linarith : √(42 : ℝ) / 14 ≤ 2 * (√(42 : ℝ) / 14)).trans g0.ge
  · exact g1.ge

theorem gapFrame_least : least gapFrame = 1 / 14 := by
  obtain ⟨-, hs, hh, hg, ha, hk⟩ := satisfiable_enlarged
  rw [← gapBound_one_two]
  refine (CenteredCodimTwoProof.gapBound_eq_iff _ _ hs hh hg ha 0 hk).mpr fun i hi => ?_
  fin_cases i
  · exact absurd rfl hi
  · simp [gapVec]
    ring

end CenteredCodimTwoControls
