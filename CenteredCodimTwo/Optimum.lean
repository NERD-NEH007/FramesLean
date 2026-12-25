import CenteredCodimTwo.Gap

/-!
The optimum: the case `R = 1` of the comparison, after sorting. The equality case, attainment and uniqueness.
-/
namespace CenteredCodimTwoProof
open Matrix
open CenteredCodimTwo (minor least parseval centered IsSpacing value equalProj gapBound)

variable {r : ℕ}

/-! ### The equally spaced list -/

/-- The scale of the equally spaced list: `h² = 12 / (n (n² - 1))`. -/
noncomputable def step (r : ℕ) : ℝ := √(12 / (((r : ℝ) + 2) * (((r : ℝ) + 2) ^ 2 - 1)))

theorem step_den_pos (r : ℕ) : 0 < ((r : ℝ) + 2) * (((r : ℝ) + 2) ^ 2 - 1) := by
  have h0 : (0 : ℝ) ≤ r := by positivity
  have : 0 < ((r : ℝ) + 2) ^ 2 - 1 := by nlinarith
  positivity

theorem step_sq (r : ℕ) : step r ^ 2 = 12 / (((r : ℝ) + 2) * (((r : ℝ) + 2) ^ 2 - 1)) :=
  Real.sq_sqrt (div_pos (by norm_num) (step_den_pos r)).le

theorem value_eq (r : ℕ) : value r = step r ^ 2 / ((r : ℝ) + 2) := by
  have hn := n_pos r
  have := step_den_pos r
  rw [step_sq, value, div_div]
  congr 1
  ring

theorem value_pos (r : ℕ) : 0 < value r := by
  rw [value_eq, step_sq]
  exact div_pos (div_pos (by norm_num) (step_den_pos r)) (n_pos r)

/-- The equally spaced unit vector with entry sum zero. -/
noncomputable def equal (r : ℕ) (i : Fin (r + 2)) : ℝ := step r * (((i : ℕ) : ℝ) - ((r : ℝ) + 1) / 2)

theorem sum_id (r : ℕ) : ∑ i : Fin (r + 2), ((i : ℕ) : ℝ) = ((r : ℝ) + 2) * ((r : ℝ) + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ)) (r + 2), sum_range_id]
  push_cast
  ring

theorem sum_sq (r : ℕ) :
    ∑ i : Fin (r + 2), ((i : ℕ) : ℝ) ^ 2 = ((r : ℝ) + 2) * ((r : ℝ) + 1) * (2 * r + 3) / 6 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ) ^ 2) (r + 2), sum_range_sq]
  push_cast
  ring

theorem equal_sum (r : ℕ) : ∑ i, equal r i = 0 := by
  simp only [equal]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_id, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

theorem equal_sum_sq (r : ℕ) : ∑ i, equal r i ^ 2 = 1 := by
  have e : ∀ i, equal r i ^ 2 = step r ^ 2 * (((i : ℕ) : ℝ) ^ 2 - ((r : ℝ) + 1) * ((i : ℕ) : ℝ) +
      ((r : ℝ) + 1) ^ 2 / 4) := fun i => by
    rw [equal]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_id, sum_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, step_sq, div_mul_eq_mul_div,
    div_eq_one_iff_eq (step_den_pos r).ne']
  push_cast
  ring

theorem equalProj_apply (i j : Fin (r + 2)) :
    equalProj r i j = (if i = j then 1 else 0) - 1 / ((r : ℝ) + 2) - equal r i * equal r j := by
  have e : equal r i * equal r j = step r ^ 2 * ((((i : ℕ) : ℝ) - ((r : ℝ) + 1) / 2) *
      (((j : ℕ) : ℝ) - ((r : ℝ) + 1) / 2)) := by
    simp only [equal]
    ring
  rw [e, step_sq, equalProj, Matrix.of_apply]
  congr 1
  rw [div_mul_eq_mul_div]
  congr 1
  ring

theorem isSpacing_equal {F : Matrix (Fin r) (Fin (r + 2)) ℝ} {σ : Equiv.Perm (Fin (r + 2))}
    (h : Fᴴ * F = (equalProj r).submatrix σ σ) : IsSpacing F fun i => equal r (σ i) := by
  refine ⟨?_, ?_, fun i j => ?_⟩
  · rw [Equiv.sum_comp σ (equal r), equal_sum]
  · rw [Equiv.sum_comp σ fun i => equal r i ^ 2, equal_sum_sq]
  · rw [h, Matrix.submatrix_apply, equalProj_apply]
    simp only [σ.injective.eq_iff]

/-- Equally spaced entries give at least the value. -/
theorem value_le_least {F : Matrix (Fin r) (Fin (r + 2)) ℝ} {σ : Equiv.Perm (Fin (r + 2))}
    (h : Fᴴ * F = (equalProj r).submatrix σ σ) : value r ≤ least F := by
  refine le_least (isSpacing_equal h) fun i j hij => ?_
  rw [value_eq]
  refine div_le_div_of_nonneg_right ?_ (n_pos r).le
  have e : (equal r (σ j) - equal r (σ i)) ^ 2 = step r ^ 2 * (((σ j : ℕ) : ℝ) - ((σ i : ℕ) : ℝ)) ^ 2 := by
    simp only [equal]
    ring
  change _ ≤ (equal r (σ j) - equal r (σ i)) ^ 2
  rw [e]
  have h1 : 1 ≤ (((σ j : ℕ) : ℝ) - ((σ i : ℕ) : ℝ)) ^ 2 := by
    have hne : (σ i : ℕ) ≠ (σ j : ℕ) := fun he => hij (σ.injective (Fin.ext he))
    rcases lt_or_gt_of_ne hne with hl | hl
    · have : ((σ i : ℕ) : ℝ) + 1 ≤ ((σ j : ℕ) : ℝ) := by exact_mod_cast hl
      nlinarith
    · have : ((σ j : ℕ) : ℝ) + 1 ≤ ((σ i : ℕ) : ℝ) := by exact_mod_cast hl
      nlinarith
  nlinarith [sq_nonneg (step r)]

/-! ### The upper bound -/

/-- After sorting, the gaps are at least `√(n L)`. -/
theorem sorted_gaps {F : Matrix (Fin r) (Fin (r + 2)) ℝ} {t : Fin (r + 2) → ℝ} (ht : IsSpacing F t) (i : Fin (r + 1)) :
    √(((r : ℝ) + 2) * least F) ≤ t (Tuple.sort t i.succ) - t (Tuple.sort t i.castSucc) := by
  have hn := n_pos r
  have hm : t (Tuple.sort t i.castSucc) ≤ t (Tuple.sort t i.succ) := Tuple.monotone_sort t i.castSucc_lt_succ.le
  refine Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr hm, ?_⟩
  have := least_le ht (i := Tuple.sort t i.castSucc) (j := Tuple.sort t i.succ)
    fun h => i.castSucc_lt_succ.ne ((Tuple.sort t).injective h)
  rw [le_div_iff₀ hn] at this
  linarith

theorem sorted_pair_sum {F : Matrix (Fin r) (Fin (r + 2)) ℝ} {t : Fin (r + 2) → ℝ} (ht : IsSpacing F t)
    (σ : Equiv.Perm (Fin (r + 2))) : ∑ i, ∑ j, (t (σ j) - t (σ i)) ^ 2 = 2 * ((r : ℝ) + 2) := by
  rw [← spacing_pair_sum ht, ← Equiv.sum_comp σ fun i => ∑ j, (t j - t i) ^ 2]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ fun j => (t j - t (σ i)) ^ 2

theorem least_le_value (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (hF : F ∈ centered r) : least F ≤ value r := by
  have hn := n_pos r
  obtain ⟨t, ht⟩ := CenteredCodimTwoProof.exists_spacing F hF
  have h := compare (k := 0) (R := 1) (Real.sqrt_nonneg (((r : ℝ) + 2) * least F)) le_rfl
    (sorted_pair_sum ht (Tuple.sort t)) fun i => by rw [ite_self, mul_one]; exact sorted_gaps ht i
  rw [Real.sq_sqrt (mul_nonneg hn.le (least_nonneg F)), mul_assoc] at h
  rw [← gapBound_one 0, gapBound_eq, le_div_iff₀ (denom_pos 0 le_rfl)]
  exact le_of_mul_le_mul_left (by linarith) hn

theorem least_eq_value_iff (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (hF : F ∈ centered r) :
    least F = value r ↔ ∃ σ : Equiv.Perm (Fin (r + 2)), Fᴴ * F = (equalProj r).submatrix σ σ := by
  have hn := n_pos r
  constructor
  · intro hL
    obtain ⟨t, ht⟩ := CenteredCodimTwoProof.exists_spacing F hF
    set σ := Tuple.sort t with hσ
    set h := √(((r : ℝ) + 2) * least F) with hhdef
    have hstep : h = step r := by
      rw [hhdef, hL, value_eq, mul_div_cancel₀ _ hn.ne', step, Real.sqrt_sq (Real.sqrt_nonneg _)]
    have he : h ^ 2 * denom r 0 1 = (r : ℝ) + 2 := by
      rw [hhdef, Real.sq_sqrt (mul_nonneg hn.le (least_nonneg F)), hL, ← gapBound_one 0, gapBound_eq, mul_assoc,
        one_div_mul_cancel (denom_pos 0 le_rfl).ne', mul_one]
    have hs := compare_eq (k := 0) (R := 1) (Real.sqrt_nonneg _) le_rfl (sorted_pair_sum ht σ)
      (fun i => by rw [ite_self, mul_one]; exact sorted_gaps ht i) he
    rw [← hhdef, hstep] at hs
    have hs' : ∀ i j, t (σ j) - t (σ i) = equal r j - equal r i := fun i j => by
      rw [hs i j]
      simp only [model, equal, sub_self, ite_self]
      ring
    have ht' : ∀ i, t (σ i) = equal r i := fun i => by
      have h1 : ∑ j, (t (σ j) - t (σ i)) = ∑ j, (equal r j - equal r i) :=
        Finset.sum_congr rfl fun j _ => hs' i j
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp σ t, ht.1, equal_sum, Finset.sum_const,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at h1
      push_cast at h1
      have h2 : ((r : ℝ) + 2) * t (σ i) = ((r : ℝ) + 2) * equal r i := by linarith
      exact mul_left_cancel₀ hn.ne' h2
    refine ⟨σ.symm, ?_⟩
    ext i j
    have h3 : ∀ i, t i = equal r (σ.symm i) := fun i => by rw [← ht', Equiv.apply_symm_apply]
    rw [ht.2.2 i j, Matrix.submatrix_apply, equalProj_apply, h3 i, h3 j]
    simp only [σ.symm.injective.eq_iff]
  · rintro ⟨σ, hσ⟩
    exact le_antisymm (CenteredCodimTwoProof.least_le_value F hF) (value_le_least hσ)

theorem isGreatest_value (r : ℕ) : IsGreatest (least '' centered r) (value r) := by
  constructor
  · obtain ⟨F, hF, ht⟩ := CenteredCodimTwoProof.exists_frame_of_spacing (equal r) (equal_sum r) (equal_sum_sq r)
    refine ⟨F, hF, (CenteredCodimTwoProof.least_eq_value_iff F hF).mpr ⟨1, ?_⟩⟩
    ext i j
    rw [ht.2.2 i j, Matrix.submatrix_apply, equalProj_apply]
    rfl
  · rintro _ ⟨F, hF, rfl⟩
    exact CenteredCodimTwoProof.least_le_value F hF

theorem optimum_unique (F G : Matrix (Fin r) (Fin (r + 2)) ℝ) (hF : F ∈ centered r) (hG : G ∈ centered r)
    (hF' : least F = value r) (hG' : least G = value r) :
    ∃ (A : Matrix (Fin r) (Fin r) ℝ) (σ : Equiv.Perm (Fin (r + 2))),
      A * Aᵀ = 1 ∧ G = A * F.submatrix id σ := by
  obtain ⟨σ, hσ⟩ := (CenteredCodimTwoProof.least_eq_value_iff F hF).mp hF'
  obtain ⟨ρ, hρ⟩ := (CenteredCodimTwoProof.least_eq_value_iff G hG).mp hG'
  have hGG : G * Gᵀ = 1 := by
    have h : G * Gᴴ = 1 := hG.1
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hσ hρ
  let τ : Equiv.Perm (Fin (r + 2)) := ρ.trans σ.symm
  let H := F.submatrix id τ
  have hH : Hᵀ * H = Gᵀ * G := by
    rw [hρ]
    ext i j
    have h1 : (Hᵀ * H) i j = (Fᵀ * F) (τ i) (τ j) := by
      simp only [Matrix.mul_apply, H, Matrix.transpose_apply, Matrix.submatrix_apply, id]
    rw [h1, hσ]
    simp only [Matrix.submatrix_apply, τ, Equiv.trans_apply, Equiv.apply_symm_apply]
  refine ⟨G * Hᵀ, τ, ?_, ?_⟩
  · calc G * Hᵀ * (G * Hᵀ)ᵀ = G * (Hᵀ * H) * Gᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = G * Gᵀ * (G * Gᵀ) := by rw [hH]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hGG, Matrix.mul_one]
  · calc G = G * Gᵀ * G := by rw [hGG, Matrix.one_mul]
      _ = G * (Hᵀ * H) := by rw [hH, Matrix.mul_assoc]
      _ = G * Hᵀ * H := by rw [Matrix.mul_assoc]

end CenteredCodimTwoProof
