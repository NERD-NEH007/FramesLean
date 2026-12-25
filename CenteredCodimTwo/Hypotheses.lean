import CenteredCodimTwo.Controls

/-!
Which hypotheses are used. First the pinned statements with a hypothesis dropped or weakened, then examples showing that
others cannot be dropped.
-/
namespace CenteredCodimTwoHypotheses
open Matrix
open CenteredCodimTwo (minor least parseval centered IsSpacing value equalProj gapBound threeFrame)
open CenteredCodimTwoProof (mem_centered isSpacing_iff model denom)
open CenteredCodimTwoControls (swapFrame gapBound_one_two sqrt_two)

variable {r : ℕ}

/-! ### Hypotheses that are not needed -/

/-- `IsSpacing F t` already makes `F` a centered frame. -/
theorem centered_of_isSpacing (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (t : Fin (r + 2) → ℝ) (ht : IsSpacing F t) :
    F ∈ centered r := ((isSpacing_iff F t).mp ht).1

/-- `minor_eq` without `hF` and `hij`. -/
theorem minor_eq_weaker (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (t : Fin (r + 2) → ℝ)
    (ht : IsSpacing F t) (c : Fin r ↪o Fin (r + 2)) {i j : Fin (r + 2)}
    (hc : Set.range c = {i, j}ᶜ) : minor F c = (t j - t i) ^ 2 / ((r : ℝ) + 2) :=
  CenteredCodimTwoProof.minor_eq F t ht c hc

theorem denom_nonneg (k : Fin (r + 1)) (R : ℝ) : 0 ≤ denom r k R := by
  have h := CenteredCodimTwoProof.model_pair_sum k R
  have : 0 ≤ ∑ i, ∑ j, (model r k R j - model r k R i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

theorem least_zero {F : Matrix (Fin r) (Fin (r + 2)) ℝ} {t : Fin (r + 2) → ℝ} (ht : IsSpacing F t)
    (hatt : ∃ i : Fin (r + 1), t i.succ - t i.castSucc = 0) : least F = 0 := by
  obtain ⟨i, hi⟩ := hatt
  have hl := CenteredCodimTwoProof.least_le ht (i := i.castSucc) (j := i.succ) i.castSucc_lt_succ.ne
  rw [hi] at hl
  exact le_antisymm (by simpa using hl) (CenteredCodimTwoProof.least_nonneg F)

/-- `least_le_gapBound` without `hF`, and with `0 ≤ h` in place of `0 < h`. -/
theorem least_le_gapBound_weaker (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (t : Fin (r + 2) → ℝ)
    (ht : IsSpacing F t) {h R : ℝ} (hh : 0 ≤ h) (hgap : ∀ i : Fin (r + 1), h ≤ t i.succ - t i.castSucc)
    (hatt : ∃ i : Fin (r + 1), t i.succ - t i.castSucc = h) (k : Fin (r + 1))
    (hk : t k.succ - t k.castSucc = R * h) : least F ≤ gapBound r k R := by
  rcases hh.lt_or_eq with hh | rfl
  · exact CenteredCodimTwoProof.least_le_gapBound F t ht hh hgap hatt k hk
  · rw [least_zero ht hatt, CenteredCodimTwoProof.gapBound_eq]
    exact one_div_nonneg.mpr (denom_nonneg k R)

/-- `gapBound_eq_iff` without `hF`, and with `0 ≤ h` in place of `0 < h`. -/
theorem gapBound_eq_iff_weaker (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (t : Fin (r + 2) → ℝ)
    (ht : IsSpacing F t) {h R : ℝ} (hh : 0 ≤ h) (hgap : ∀ i : Fin (r + 1), h ≤ t i.succ - t i.castSucc)
    (hatt : ∃ i : Fin (r + 1), t i.succ - t i.castSucc = h) (k : Fin (r + 1))
    (hk : t k.succ - t k.castSucc = R * h) :
    least F = gapBound r k R ↔ ∀ i : Fin (r + 1), i ≠ k → t i.succ - t i.castSucc = h := by
  rcases hh.lt_or_eq with hh | rfl
  · exact CenteredCodimTwoProof.gapBound_eq_iff F t ht hh hgap hatt k hk
  rw [least_zero ht hatt, CenteredCodimTwoProof.gapBound_eq]
  constructor
  · intro h0 i hi
    exfalso
    have hD : denom r k R = 0 := by simpa using h0.symm
    have h1 := CenteredCodimTwoProof.model_pair_sum k R
    rw [hD, mul_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _).mp h1
      i.castSucc (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp h2 i.succ (Finset.mem_univ _)
    rw [CenteredCodimTwoProof.model_gap, if_neg hi] at h3
    norm_num at h3
  · intro hall
    exfalso
    have hc : ∀ i, t i = t 0 := fun i => by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        rw [← ih]
        by_cases hi : i = k
        · rw [hi]
          linarith
        · linarith [hall i hi]
    have h1 := CenteredCodimTwoProof.spacing_pair_sum ht
    have h2 : ∀ i j, (t j - t i) ^ 2 = 0 := fun i j => by rw [hc i, hc j, sub_self, zero_pow two_ne_zero]
    simp only [h2, Finset.sum_const_zero] at h1
    linarith [CenteredCodimTwoProof.n_pos r]

/-- The direction from right to left of `least_eq_value_iff` does not use `hF`. -/
theorem least_eq_value_of_gram (F : Matrix (Fin r) (Fin (r + 2)) ℝ)
    (h : ∃ σ : Equiv.Perm (Fin (r + 2)), Fᴴ * F = (equalProj r).submatrix σ σ) : least F = value r := by
  obtain ⟨σ, hσ⟩ := h
  exact (CenteredCodimTwoProof.least_eq_value_iff F
    (centered_of_isSpacing F _ (CenteredCodimTwoProof.isSpacing_equal hσ))).mpr ⟨σ, hσ⟩

/-! ### `hF` in `least_eq_value_iff` and `optimum_unique` -/

/-- `(1, 1, 1) / √6`: least squared minor `1/6`, not centered. -/
noncomputable def flatFrame : Matrix (Fin 1) (Fin (1 + 2)) ℝ := Matrix.of fun _ _ => √6 / 6

theorem flatFrame_least : least flatFrame = value 1 := by
  obtain ⟨c0, -⟩ := CenteredCodimTwoProof.exists_emb (r := 1) (i := 0) (j := 1) (by decide)
  have : Nonempty (Fin 1 ↪o Fin (1 + 2)) := ⟨c0⟩
  have h : ∀ c : Fin 1 ↪o Fin (1 + 2), minor flatFrame c = 1 / 6 := fun c => by
    rw [minor, Real.norm_eq_abs, sq_abs, Matrix.det_unique]
    change (√6 / 6) ^ 2 = 1 / 6
    linear_combination (1 / 36) * CenteredCodimTwoProof.sqrt_six
  rw [CenteredCodimTwoProof.value_one]
  simp only [least, h, ciInf_const]

theorem flatFrame_not_centered : flatFrame ∉ centered 1 := fun h => by
  have h0 := (mem_centered.mp h).2 0
  have h6 : 0 < √(6 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  simp [flatFrame] at h0

/-- `least_eq_value_iff` without `hF` is false. -/
theorem iff_needs_centered :
    ¬ ∀ (r : ℕ) (F : Matrix (Fin r) (Fin (r + 2)) ℝ),
      (least F = value r ↔ ∃ σ : Equiv.Perm (Fin (r + 2)), Fᴴ * F = (equalProj r).submatrix σ σ) := fun H => by
  obtain ⟨σ, hσ⟩ := (H 1 flatFrame).mp flatFrame_least
  exact flatFrame_not_centered (centered_of_isSpacing _ _ (CenteredCodimTwoProof.isSpacing_equal hσ))

/-- `optimum_unique` without `hF` is false. -/
theorem unique_needs_hF :
    ¬ ∀ (r : ℕ) (F G : Matrix (Fin r) (Fin (r + 2)) ℝ), G ∈ centered r → least F = value r → least G = value r →
      ∃ (A : Matrix (Fin r) (Fin r) ℝ) (σ : Equiv.Perm (Fin (r + 2))), A * Aᵀ = 1 ∧ G = A * F.submatrix id σ :=
  fun H => by
  obtain ⟨A, σ, -, h⟩ := H 1 flatFrame threeFrame CenteredCodimTwoProof.threeFrame_spec.1 flatFrame_least
    (CenteredCodimTwoProof.threeFrame_spec.2.1.trans CenteredCodimTwoProof.value_one.symm)
  have h6 : 0 < √(6 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  rw [Matrix.mul_apply] at h0 h1
  have h2 : threeFrame 0 0 = threeFrame 0 1 := h0.trans h1.symm
  simp [threeFrame] at h2
  linarith

/-- `optimum_unique` without `hG` is false. -/
theorem unique_needs_hG :
    ¬ ∀ (r : ℕ) (F G : Matrix (Fin r) (Fin (r + 2)) ℝ), F ∈ centered r → least F = value r → least G = value r →
      ∃ (A : Matrix (Fin r) (Fin r) ℝ) (σ : Equiv.Perm (Fin (r + 2))), A * Aᵀ = 1 ∧ G = A * F.submatrix id σ :=
  fun H => by
  obtain ⟨A, σ, -, h⟩ := H 1 threeFrame flatFrame CenteredCodimTwoProof.threeFrame_spec.1
    (CenteredCodimTwoProof.threeFrame_spec.2.1.trans CenteredCodimTwoProof.value_one.symm) flatFrame_least
  have h6 : 0 < √(6 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h0 : ∀ j, √6 / 6 = A 0 0 * threeFrame 0 (σ j) := fun j => by
    have := congrFun (congrFun h 0) j
    rw [Matrix.mul_apply, Fin.sum_univ_one] at this
    exact this
  have h1 := h0 (σ.symm 0)
  have h2 := h0 (σ.symm 1)
  rw [Equiv.apply_symm_apply] at h1 h2
  simp [threeFrame] at h1 h2
  rw [h1] at h2
  linarith

/-! ### `hh`, `hgap` and `hatt` -/

/-- `(0, -1, 1) / √2`, which fits `swapFrame`. -/
noncomputable def foldVec : Fin (1 + 2) → ℝ := ![0, -(√2 / 2), √2 / 2]

theorem foldVec_spacing : IsSpacing swapFrame foldVec := by
  refine (isSpacing_iff swapFrame foldVec).mpr ⟨CenteredCodimTwoControls.swapFrame_centered, ?_, ?_, fun a => ?_⟩
  · simp [foldVec, Fin.sum_univ_succ]
  · simp [foldVec, Fin.sum_univ_succ]
    linear_combination (1 / 2) * sqrt_two
  · have e2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    fin_cases a
    simp [foldVec, swapFrame, threeFrame, Fin.sum_univ_succ, e2]

theorem foldVec_neg_spacing : IsSpacing swapFrame fun i => -foldVec i := by
  obtain ⟨h0, h1, h⟩ := foldVec_spacing
  refine ⟨by rw [Finset.sum_neg_distrib, h0, neg_zero], by simpa using h1, fun i j => ?_⟩
  rw [h i j]
  ring

theorem swap_eq_bound : least swapFrame = gapBound 1 0 1 := by
  rw [CenteredCodimTwoControls.swapFrame_least, CenteredCodimTwoProof.gapBound_one, CenteredCodimTwoProof.value_one]

/-- `gapBound_eq_iff` fails for `h < 0`: `t = (0, -1, 1) / √2`, `h = -1 / √2`, `R = 1`, `k = 0`. -/
theorem eq_iff_needs_hh :
    ¬ ∀ (r : ℕ) (F : Matrix (Fin r) (Fin (r + 2)) ℝ), F ∈ centered r → ∀ t : Fin (r + 2) → ℝ, IsSpacing F t →
      ∀ h R : ℝ, (∀ i : Fin (r + 1), h ≤ t i.succ - t i.castSucc) →
        (∃ i : Fin (r + 1), t i.succ - t i.castSucc = h) → ∀ k : Fin (r + 1), t k.succ - t k.castSucc = R * h →
          (least F = gapBound r k R ↔ ∀ i : Fin (r + 1), i ≠ k → t i.succ - t i.castSucc = h) := fun H => by
  have h2 : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have g0 : foldVec (0 : Fin (1 + 1)).succ - foldVec (0 : Fin (1 + 1)).castSucc = -(√2 / 2) := by simp [foldVec]
  have g1 : foldVec (1 : Fin (1 + 1)).succ - foldVec (1 : Fin (1 + 1)).castSucc = √2 := by simp [foldVec]
  have h1 := (H 1 swapFrame CenteredCodimTwoControls.swapFrame_centered foldVec foldVec_spacing (-(√2 / 2)) 1
    (fun i => by
      fin_cases i
      · exact g0.ge
      · exact (by linarith : -(√(2 : ℝ) / 2) ≤ √2).trans g1.ge) ⟨0, g0⟩ 0 (by rw [g0, one_mul])).mp swap_eq_bound 1 (by decide)
  rw [g1] at h1
  linarith

/-- `gapBound_eq_iff` fails without `hgap`: `t = (0, 1, -1) / √2`, `h = 1 / √2`, `R = 1`, `k = 0`. -/
theorem eq_iff_needs_hgap :
    ¬ ∀ (r : ℕ) (F : Matrix (Fin r) (Fin (r + 2)) ℝ), F ∈ centered r → ∀ t : Fin (r + 2) → ℝ, IsSpacing F t →
      ∀ h R : ℝ, 0 < h → (∃ i : Fin (r + 1), t i.succ - t i.castSucc = h) →
        ∀ k : Fin (r + 1), t k.succ - t k.castSucc = R * h →
          (least F = gapBound r k R ↔ ∀ i : Fin (r + 1), i ≠ k → t i.succ - t i.castSucc = h) := fun H => by
  have h2 : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have g0 : -foldVec (0 : Fin (1 + 1)).succ - -foldVec (0 : Fin (1 + 1)).castSucc = √2 / 2 := by simp [foldVec]
  have g1 : -foldVec (1 : Fin (1 + 1)).succ - -foldVec (1 : Fin (1 + 1)).castSucc = -√2 := by
    simp [foldVec]
    ring
  have h1 := (H 1 swapFrame CenteredCodimTwoControls.swapFrame_centered _ foldVec_neg_spacing (√2 / 2) 1 (by positivity)
    ⟨0, g0⟩ 0 (g0.trans (one_mul _).symm)).mp swap_eq_bound 1 (by decide)
  have h3 := g1.symm.trans h1
  linarith

/-- `(2, -3, 1) / √14`. -/
noncomputable def mirrorFrame : Matrix (Fin 1) (Fin (1 + 2)) ℝ := !![√14 / 7, -(3 * √14 / 14), √14 / 14]

/-- `(-4, -1, 5) / √42`. -/
noncomputable def mirrorVec : Fin (1 + 2) → ℝ := ![-(2 * √42 / 21), -(√42 / 42), 5 * √42 / 42]

theorem mirrorFrame_centered : mirrorFrame ∈ centered 1 := by
  have h : √(14 : ℝ) * √14 = 14 := Real.mul_self_sqrt (by norm_num)
  refine mem_centered.mpr ⟨fun a b => ?_, fun a => ?_⟩
  · fin_cases a; fin_cases b
    simp [mirrorFrame, Fin.sum_univ_succ]
    linear_combination (1 / 14) * h
  · fin_cases a
    simp [mirrorFrame, Fin.sum_univ_succ]
    ring

theorem mirrorFrame_spacing : IsSpacing mirrorFrame mirrorVec := by
  have h : √(42 : ℝ) * √42 = 42 := Real.mul_self_sqrt (by norm_num)
  refine (isSpacing_iff mirrorFrame mirrorVec).mpr ⟨mirrorFrame_centered, ?_, ?_, fun a => ?_⟩
  · simp [mirrorVec, Fin.sum_univ_succ]
    ring
  · simp [mirrorVec, Fin.sum_univ_succ]
    linear_combination (1 / 42) * h
  · fin_cases a
    simp [mirrorFrame, mirrorVec, Fin.sum_univ_succ]
    ring

/-- `gapBound_eq_iff` fails without `hatt`: the gaps are `3 / √42` and `6 / √42`, `h = (3 / 2) / √42`, `R = 2`,
`k = 0`; both sides of the bound are `1/14`, but the other gap is `4 h`. -/
theorem eq_iff_needs_hatt :
    ¬ ∀ (r : ℕ) (F : Matrix (Fin r) (Fin (r + 2)) ℝ), F ∈ centered r → ∀ t : Fin (r + 2) → ℝ, IsSpacing F t →
      ∀ h R : ℝ, 0 < h → (∀ i : Fin (r + 1), h ≤ t i.succ - t i.castSucc) →
        ∀ k : Fin (r + 1), t k.succ - t k.castSucc = R * h →
          (least F = gapBound r k R ↔ ∀ i : Fin (r + 1), i ≠ k → t i.succ - t i.castSucc = h) := fun H => by
  have h2 : 0 < √(42 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have g0 : mirrorVec (0 : Fin (1 + 1)).succ - mirrorVec (0 : Fin (1 + 1)).castSucc = √42 / 14 := by
    simp [mirrorVec]
    ring
  have g1 : mirrorVec (1 : Fin (1 + 1)).succ - mirrorVec (1 : Fin (1 + 1)).castSucc = √42 / 7 := by
    simp [mirrorVec]
    ring
  have hL : least mirrorFrame = gapBound 1 1 2 :=
    (CenteredCodimTwoProof.gapBound_eq_iff mirrorFrame mirrorVec mirrorFrame_spacing (h := √42 / 14) (by positivity)
      (fun i => by
        fin_cases i
        · exact g0.ge
        · exact (by linarith : √(42 : ℝ) / 14 ≤ √42 / 7).trans g1.ge) ⟨0, g0⟩ 1 (g1.trans (by ring))).mpr fun i hi => by
      fin_cases i
      · exact g0
      · exact absurd rfl hi
  have hB : gapBound 1 1 2 = gapBound 1 0 2 := by
    simp only [gapBound]
    norm_num
  have h1 := (H 1 mirrorFrame mirrorFrame_centered mirrorVec mirrorFrame_spacing (√42 / 28) 2 (by positivity)
    (fun i => by
      fin_cases i
      · exact (by linarith : √(42 : ℝ) / 28 ≤ √42 / 14).trans g0.ge
      · exact (by linarith : √(42 : ℝ) / 28 ≤ √42 / 7).trans g1.ge) 0 (g0.trans (by ring))).mp (hL.trans hB) 1 (by decide)
  rw [g1] at h1
  linarith

/-- `(0, 3, 1, 2)`: the columns of `fourFrame` in this order fit `t = (-3, 3, -1, 1) / √20`. -/
def order : Equiv.Perm (Fin (2 + 2)) := Equiv.swap 1 3 * Equiv.swap 2 3

theorem gapBound_two_three : gapBound 2 0 3 = 1 / 56 := by
  simp only [gapBound]
  norm_num

/-- `least_le_gapBound` fails without `hgap`: for `t = (-3, 3, -1, 1) / √20` the gaps are `6, -4, 2` over `√20`. With
`h = 2 / √20`, `R = 3`, `k = 0` the bound is `1/56`, and the least squared minor is `1/20`. -/
theorem gapBound_needs_hgap :
    ¬ ∀ (r : ℕ) (F : Matrix (Fin r) (Fin (r + 2)) ℝ), F ∈ centered r → ∀ t : Fin (r + 2) → ℝ, IsSpacing F t →
      ∀ h R : ℝ, 0 < h → (∃ i : Fin (r + 1), t i.succ - t i.castSucc = h) →
        ∀ k : Fin (r + 1), t k.succ - t k.castSucc = R * h → least F ≤ gapBound r k R := fun H => by
  have o0 : ((order 0 : Fin (2 + 2)) : ℕ) = 0 := by decide
  have o1 : ((order 1 : Fin (2 + 2)) : ℕ) = 3 := by decide
  have o2 : ((order 2 : Fin (2 + 2)) : ℕ) = 1 := by decide
  have o3 : ((order 3 : Fin (2 + 2)) : ℕ) = 2 := by decide
  obtain ⟨F, hF, ht⟩ := CenteredCodimTwoProof.exists_frame_of_spacing
    (fun i => CenteredCodimTwoProof.equal 2 (order i))
    (by rw [Equiv.sum_comp order (CenteredCodimTwoProof.equal 2), CenteredCodimTwoProof.equal_sum])
    (by rw [Equiv.sum_comp order fun i => CenteredCodimTwoProof.equal 2 i ^ 2, CenteredCodimTwoProof.equal_sum_sq])
  have hL : least F = value 2 := least_eq_value_of_gram F ⟨order, by
    ext i j
    rw [ht.2.2 i j, Matrix.submatrix_apply, CenteredCodimTwoProof.equalProj_apply]
    simp only [order.injective.eq_iff]⟩
  have hs : 0 < CenteredCodimTwoProof.step 2 :=
    Real.sqrt_pos.mpr (div_pos (by norm_num) (CenteredCodimTwoProof.step_den_pos 2))
  have h1 := H 2 F hF _ ht (CenteredCodimTwoProof.step 2) 3 hs
    ⟨2, by
      change CenteredCodimTwoProof.equal 2 (order 3) - CenteredCodimTwoProof.equal 2 (order 2) = _
      simp only [CenteredCodimTwoProof.equal, o2, o3]
      push_cast
      ring⟩ 0 (by
      change CenteredCodimTwoProof.equal 2 (order 1) - CenteredCodimTwoProof.equal 2 (order 0) = _
      simp only [CenteredCodimTwoProof.equal, o0, o1]
      push_cast
      ring)
  rw [hL, CenteredCodimTwoProof.value_two, gapBound_two_three] at h1
  norm_num at h1

/-! ### `hR` in `gapBound_attained` -/

/-- `gapBound_attained` fails for `R = 1/2`: at `r = 1`, `k = 0` the bound is `2/7`, above the value `1/6`. -/
theorem attained_needs_hR :
    ¬ ∀ (r : ℕ), 1 ≤ r → ∀ (k : Fin (r + 1)) (R : ℝ), ∃ F ∈ centered r, ∃ (t : Fin (r + 2) → ℝ) (h : ℝ),
      IsSpacing F t ∧ 0 < h ∧ (∀ i : Fin (r + 1), i ≠ k → t i.succ - t i.castSucc = h) ∧
        t k.succ - t k.castSucc = R * h ∧ least F = gapBound r k R := fun H => by
  obtain ⟨F, hF, t, h, -, -, -, -, hL⟩ := H 1 le_rfl 0 (1 / 2)
  have h1 := CenteredCodimTwoProof.least_le_value F hF
  have h2 : gapBound 1 0 (1 / 2) = 2 / 7 := by
    simp only [gapBound]
    norm_num
  rw [hL, h2, CenteredCodimTwoProof.value_one] at h1
  norm_num at h1

end CenteredCodimTwoHypotheses
