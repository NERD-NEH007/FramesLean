import CenteredCodimTwo.Points
import Mathlib.Data.Fin.Tuple.Sort

/-!
The comparison behind both bounds. `model k R` is the list `0, 1, …` with gap number `k` stretched to `R`; at `R = 1` it is
equally spaced. A list whose gaps dominate those of `h • model k R` has a larger sum of squared differences.
-/
namespace CenteredCodimTwoProof
open Matrix
open CenteredCodimTwo (minor least parseval centered IsSpacing value equalProj gapBound)

variable {r : ℕ}

/-! ### Sums -/

theorem pair_sum {n : ℕ} (x : Fin n → ℝ) :
    ∑ i, ∑ j, (x j - x i) ^ 2 = 2 * (n * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2) := by
  have h : ∀ i j, (x j - x i) ^ 2 = x j ^ 2 - 2 * x i * x j + x i ^ 2 := fun i j => by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- The list `0, 1, 2, …` with every entry after number `k` moved up by `R - 1`. -/
noncomputable def model (r : ℕ) (k : Fin (r + 1)) (R : ℝ) (i : Fin (r + 2)) : ℝ :=
  ((i : ℕ) : ℝ) + if (k : ℕ) < (i : ℕ) then R - 1 else 0

/-- The denominator of `gapBound`. -/
noncomputable def denom (r : ℕ) (k : Fin (r + 1)) (R : ℝ) : ℝ :=
  ((r : ℝ) + 2) ^ 2 * (((r : ℝ) + 2) ^ 2 - 1) / 12 +
    (((k : ℕ) : ℝ) + 1) * (((r : ℝ) + 2) - (((k : ℕ) : ℝ) + 1)) * (R - 1) * (((r : ℝ) + 2) + R - 1)

theorem sum_range_id (m : ℕ) : ∑ i ∈ Finset.range m, (i : ℝ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_range_sq (m : ℕ) : ∑ i ∈ Finset.range m, (i : ℝ) ^ 2 = m * (m - 1) * (2 * m - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_range_step (c : ℝ) (k d : ℕ) :
    ∑ i ∈ Finset.range (k + 1 + d), (if k < i then c else 0) = c * d := by
  induction d with
  | zero =>
    rw [add_zero, Finset.sum_eq_zero, Nat.cast_zero, mul_zero]
    intro i hi
    rw [if_neg]
    have := Finset.mem_range.mp hi
    omega
  | succ d ih => rw [← add_assoc, Finset.sum_range_succ, ih, if_pos (by omega)]; push_cast; ring

theorem sum_range_step_mul (c : ℝ) (k d : ℕ) :
    ∑ i ∈ Finset.range (k + 1 + d), (i : ℝ) * (if k < i then c else 0) = c * (d * (k + 1) + d * (d - 1) / 2) := by
  induction d with
  | zero =>
    rw [add_zero, Finset.sum_eq_zero]
    · simp
    intro i hi
    rw [if_neg, mul_zero]
    have := Finset.mem_range.mp hi
    omega
  | succ d ih => rw [← add_assoc, Finset.sum_range_succ, ih, if_pos (by omega)]; push_cast; ring

theorem model_sums (k : Fin (r + 1)) (R : ℝ) :
    ((r : ℝ) + 2) * ∑ i, model r k R i ^ 2 - (∑ i, model r k R i) ^ 2 = denom r k R := by
  obtain ⟨d, hd⟩ : ∃ d, r + 2 = (k : ℕ) + 1 + d := ⟨r + 1 - k, by omega⟩
  have hr : (r : ℝ) = (k : ℕ) + d - 1 := by
    have : ((r + 2 : ℕ) : ℝ) = ((k : ℕ) + 1 + d : ℕ) := by rw [hd]
    push_cast at this
    linarith
  have h1 : ∑ i, model r k R i = ((r : ℝ) + 2) * ((r : ℝ) + 1) / 2 + (R - 1) * d := by
    refine (Fin.sum_univ_eq_sum_range
      (fun i : ℕ => (i : ℝ) + if (k : ℕ) < i then R - 1 else 0) (r + 2)).trans ?_
    rw [Finset.sum_add_distrib, sum_range_id, hd, sum_range_step, ← hd]
    push_cast
    ring
  have h2 : ∑ i, model r k R i ^ 2 = ((r : ℝ) + 2) * ((r : ℝ) + 1) * (2 * r + 3) / 6 +
      2 * ((R - 1) * (d * ((k : ℕ) + 1) + d * (d - 1) / 2)) + (R - 1) ^ 2 * d := by
    refine (Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ((i : ℝ) + if (k : ℕ) < i then R - 1 else 0) ^ 2) (r + 2)).trans ?_
    have h : ∀ i : ℕ, ((i : ℝ) + if (k : ℕ) < i then R - 1 else 0) ^ 2 =
        (i : ℝ) ^ 2 + 2 * ((i : ℝ) * if (k : ℕ) < i then R - 1 else 0) + if (k : ℕ) < i then (R - 1) ^ 2 else 0 := by
      intro i
      split_ifs <;> ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_range_sq, hd, sum_range_step, sum_range_step_mul, ← hd]
    push_cast
    ring
  rw [h1, h2, denom, hr]
  ring

theorem model_pair_sum (k : Fin (r + 1)) (R : ℝ) :
    ∑ i, ∑ j, (model r k R j - model r k R i) ^ 2 = 2 * denom r k R := by
  rw [pair_sum, ← model_sums]
  push_cast
  ring

theorem spacing_pair_sum {F : Matrix (Fin r) (Fin (r + 2)) ℝ} {t : Fin (r + 2) → ℝ} (ht : IsSpacing F t) :
    ∑ i, ∑ j, (t j - t i) ^ 2 = 2 * ((r : ℝ) + 2) := by
  rw [pair_sum, ht.1, ht.2.1]
  push_cast
  ring

/-! ### The model list -/

theorem model_gap (k : Fin (r + 1)) (R : ℝ) (i : Fin (r + 1)) :
    model r k R i.succ - model r k R i.castSucc = if i = k then R else 1 := by
  simp only [model, Fin.val_succ, Fin.val_castSucc]
  rcases lt_trichotomy (i : ℕ) k with h | h | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by rintro rfl; omega)]
    push_cast
    ring
  · rw [if_pos (by omega), if_neg (by omega), if_pos (Fin.ext h)]
    push_cast
    ring
  · rw [if_pos (by omega), if_pos h, if_neg (by rintro rfl; omega)]
    push_cast
    ring

theorem model_sub (k : Fin (r + 1)) {R : ℝ} (hR : 1 ≤ R) {i j : Fin (r + 2)} (hij : i < j) :
    1 ≤ model r k R j - model r k R i := by
  have h : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij
  have h' : (i : ℕ) < j := hij
  simp only [model]
  split_ifs <;> first | (exfalso; omega) | linarith

theorem denom_pos (k : Fin (r + 1)) {R : ℝ} (hR : 1 ≤ R) : 0 < denom r k R := by
  have hk : ((k : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp k.2
  have h0 : (0 : ℝ) ≤ r := by positivity
  have h1 : 0 ≤ (((k : ℕ) : ℝ) + 1) * (((r : ℝ) + 2) - (((k : ℕ) : ℝ) + 1)) * (R - 1) * (((r : ℝ) + 2) + R - 1) := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) (by linarith)
  have h2 : 0 < ((r : ℝ) + 2) ^ 2 * (((r : ℝ) + 2) ^ 2 - 1) / 12 := by
    have : 0 < ((r : ℝ) + 2) ^ 2 - 1 := by nlinarith
    positivity
  unfold denom
  linarith

theorem gapBound_eq (k : Fin (r + 1)) (R : ℝ) : gapBound r k R = 1 / denom r k R := rfl

theorem gapBound_one (k : Fin (r + 1)) : gapBound r k 1 = value r := by
  rw [gapBound, value]
  simp only [sub_self, mul_zero, zero_mul, add_zero]
  rw [one_div_div]

/-! ### The comparison -/

theorem dominates {s x : Fin (r + 2) → ℝ} {h : ℝ} (hh : 0 ≤ h) (hx : Monotone x)
    (hs : ∀ i : Fin (r + 1), h * (x i.succ - x i.castSucc) ≤ s i.succ - s i.castSucc) {i j : Fin (r + 2)} (hij : i ≤ j) :
    0 ≤ h * (x j - x i) ∧ h * (x j - x i) ≤ s j - s i := by
  have hm : Monotone fun i => s i - h * x i := Fin.monotone_iff_le_succ.mpr fun i => by
    have := hs i
    change s i.castSucc - h * x i.castSucc ≤ s i.succ - h * x i.succ
    linarith
  have h1 : s i - h * x i ≤ s j - h * x j := hm hij
  exact ⟨mul_nonneg hh (sub_nonneg.mpr (hx hij)), by linarith⟩

theorem dominates_sq {s x : Fin (r + 2) → ℝ} {h : ℝ} (hh : 0 ≤ h) (hx : Monotone x)
    (hs : ∀ i : Fin (r + 1), h * (x i.succ - x i.castSucc) ≤ s i.succ - s i.castSucc) (i j : Fin (r + 2)) :
    h ^ 2 * (x j - x i) ^ 2 ≤ (s j - s i) ^ 2 := by
  rw [← mul_pow]
  rcases le_total i j with hij | hij
  · obtain ⟨h1, h2⟩ := dominates hh hx hs hij
    exact pow_le_pow_left₀ h1 h2 2
  · obtain ⟨h1, h2⟩ := dominates hh hx hs hij
    have := pow_le_pow_left₀ h1 h2 2
    nlinarith

/-- The inequality `h² D ≤ n` for a list with gaps at least those of `h • model k R`. -/
theorem compare {s : Fin (r + 2) → ℝ} {h R : ℝ} {k : Fin (r + 1)} (hh : 0 ≤ h) (hR : 1 ≤ R)
    (h2 : ∑ i, ∑ j, (s j - s i) ^ 2 = 2 * ((r : ℝ) + 2))
    (hs : ∀ i : Fin (r + 1), h * (if i = k then R else 1) ≤ s i.succ - s i.castSucc) :
    h ^ 2 * denom r k R ≤ (r : ℝ) + 2 := by
  have hx : Monotone (model r k R) := Fin.monotone_iff_le_succ.mpr fun i => by
    have := model_sub k hR i.castSucc_lt_succ
    linarith
  have hle : ∑ i, ∑ j, h ^ 2 * (model r k R j - model r k R i) ^ 2 ≤ ∑ i, ∑ j, (s j - s i) ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      dominates_sq hh hx (fun i => by rw [model_gap]; exact hs i) i j
  simp_rw [← Finset.mul_sum] at hle
  rw [model_pair_sum, h2] at hle
  linarith

/-- In case of equality the list is `h • model k R` up to a translation. -/
theorem compare_eq {s : Fin (r + 2) → ℝ} {h R : ℝ} {k : Fin (r + 1)} (hh : 0 ≤ h) (hR : 1 ≤ R)
    (h2 : ∑ i, ∑ j, (s j - s i) ^ 2 = 2 * ((r : ℝ) + 2))
    (hs : ∀ i : Fin (r + 1), h * (if i = k then R else 1) ≤ s i.succ - s i.castSucc)
    (he : h ^ 2 * denom r k R = (r : ℝ) + 2) (i j : Fin (r + 2)) :
    s j - s i = h * (model r k R j - model r k R i) := by
  have hx : Monotone (model r k R) := Fin.monotone_iff_le_succ.mpr fun i => by
    have := model_sub k hR i.castSucc_lt_succ
    linarith
  have hs' : ∀ i : Fin (r + 1), h * (model r k R i.succ - model r k R i.castSucc) ≤ s i.succ - s i.castSucc :=
    fun i => by rw [model_gap]; exact hs i
  have hle := fun i j => dominates_sq hh hx hs' i j
  have hsum : ∑ i, ∑ j, h ^ 2 * (model r k R j - model r k R i) ^ 2 = ∑ i, ∑ j, (s j - s i) ^ 2 := by
    simp_rw [← Finset.mul_sum]
    rw [model_pair_sum, h2]
    linarith
  have h3 := (Finset.sum_eq_sum_iff_of_le fun i _ => Finset.sum_le_sum fun j _ => hle i j).mp hsum
  have h4 : ∀ i j, h ^ 2 * (model r k R j - model r k R i) ^ 2 = (s j - s i) ^ 2 := fun i j =>
    (Finset.sum_eq_sum_iff_of_le fun j _ => hle i j).mp (h3 i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have h5 : ∀ i j, i ≤ j → s j - s i = h * (model r k R j - model r k R i) := fun i j hij => by
    obtain ⟨h6, h7⟩ := dominates hh hx hs' hij
    have h8 := h4 i j
    rw [← mul_pow] at h8
    exact ((pow_left_inj₀ h6 (h6.trans h7) two_ne_zero).mp h8).symm
  rcases le_total i j with hij | hij
  · exact h5 i j hij
  · have := h5 j i hij
    linarith

/-! ### One enlarged gap -/

theorem least_le_gapBound (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (t : Fin (r + 2) → ℝ)
    (ht : IsSpacing F t) {h R : ℝ} (hh : 0 < h) (hgap : ∀ i : Fin (r + 1), h ≤ t i.succ - t i.castSucc)
    (hatt : ∃ i : Fin (r + 1), t i.succ - t i.castSucc = h) (k : Fin (r + 1))
    (hk : t k.succ - t k.castSucc = R * h) : least F ≤ gapBound r k R := by
  have hn := n_pos r
  have hR : 1 ≤ R := by
    have := hgap k
    rw [hk] at this
    exact le_of_mul_le_mul_right (by linarith) hh
  have hc := compare (k := k) hh.le hR (spacing_pair_sum ht) fun i => by
    split_ifs with hi
    · rw [hi, hk, mul_comm]
    · simpa using hgap i
  obtain ⟨i, hi⟩ := hatt
  have hl := least_le ht (i := i.castSucc) (j := i.succ) i.castSucc_lt_succ.ne
  rw [hi] at hl
  refine hl.trans ?_
  rw [gapBound_eq, div_le_div_iff₀ hn (denom_pos k hR)]
  linarith

theorem gapBound_eq_iff (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (t : Fin (r + 2) → ℝ)
    (ht : IsSpacing F t) {h R : ℝ} (hh : 0 < h) (hgap : ∀ i : Fin (r + 1), h ≤ t i.succ - t i.castSucc)
    (hatt : ∃ i : Fin (r + 1), t i.succ - t i.castSucc = h) (k : Fin (r + 1))
    (hk : t k.succ - t k.castSucc = R * h) :
    least F = gapBound r k R ↔ ∀ i : Fin (r + 1), i ≠ k → t i.succ - t i.castSucc = h := by
  have hn := n_pos r
  have hR : 1 ≤ R := by
    have := hgap k
    rw [hk] at this
    exact le_of_mul_le_mul_right (by linarith) hh
  have hD := denom_pos k hR
  have hs : ∀ i : Fin (r + 1), h * (if i = k then R else 1) ≤ t i.succ - t i.castSucc := fun i => by
    split_ifs with hi
    · rw [hi, hk, mul_comm]
    · simpa using hgap i
  have hleast : least F = h ^ 2 / ((r : ℝ) + 2) := by
    refine le_antisymm ?_ (le_least ht fun i j hij => ?_)
    · obtain ⟨i, hi⟩ := hatt
      have hl := least_le ht (i := i.castSucc) (j := i.succ) i.castSucc_lt_succ.ne
      rwa [hi] at hl
    · refine div_le_div_of_nonneg_right ?_ hn.le
      have hm : Monotone (model r k 1) := Fin.monotone_iff_le_succ.mpr fun i => by
        have := model_sub k le_rfl i.castSucc_lt_succ
        linarith
      have h1 := dominates_sq (s := t) hh.le hm (fun i => by rw [model_gap, ite_self, mul_one]; exact hgap i) i j
      have h2 : 1 ≤ (model r k 1 j - model r k 1 i) ^ 2 := by
        rcases lt_or_gt_of_ne hij with hij | hij
        · nlinarith [model_sub k le_rfl hij]
        · nlinarith [model_sub k le_rfl hij]
      nlinarith [sq_nonneg h]
  have hiff : least F = gapBound r k R ↔ h ^ 2 * denom r k R = (r : ℝ) + 2 := by
    rw [hleast, gapBound_eq, div_eq_div_iff hn.ne' hD.ne', one_mul]
  rw [hiff]
  constructor
  · intro he i hi
    have := compare_eq hh.le hR (spacing_pair_sum ht) hs he i.castSucc i.succ
    rwa [model_gap, if_neg hi, mul_one] at this
  · intro hall
    have hg : ∀ i : Fin (r + 1), t i.succ - h * model r k R i.succ = t i.castSucc - h * model r k R i.castSucc :=
      fun i => by
        have h1 := model_gap k R i
        have h2 : t i.succ - t i.castSucc = h * (if i = k then R else 1) := by
          split_ifs with hi
          · rw [hi, hk, mul_comm]
          · rw [hall i hi, mul_one]
        rw [← h1] at h2
        linarith
    have hconst : ∀ i, t i - h * model r k R i = t 0 - h * model r k R 0 := fun i => by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => rw [hg i, ih]
    have hall' : ∀ i j, (t j - t i) ^ 2 = h ^ 2 * (model r k R j - model r k R i) ^ 2 := fun i j => by
      rw [← mul_pow]
      congr 1
      linarith [hconst i, hconst j]
    have h1 := spacing_pair_sum ht
    simp_rw [hall', ← Finset.mul_sum] at h1
    rw [model_pair_sum] at h1
    linarith

theorem gapBound_attained (hr : 1 ≤ r) (k : Fin (r + 1)) {R : ℝ} (hR : 1 ≤ R) :
    ∃ F ∈ centered r, ∃ (t : Fin (r + 2) → ℝ) (h : ℝ), IsSpacing F t ∧ 0 < h ∧
      (∀ i : Fin (r + 1), i ≠ k → t i.succ - t i.castSucc = h) ∧ t k.succ - t k.castSucc = R * h ∧
        least F = gapBound r k R := by
  have hn := n_pos r
  have hD := denom_pos k hR
  have hm := model_sums k R
  set S := ∑ i, model r k R i with hS
  set h := √(((r : ℝ) + 2) / denom r k R) with hhdef
  have hh : 0 < h := Real.sqrt_pos.mpr (div_pos hn hD)
  have hh2 : h ^ 2 * denom r k R = (r : ℝ) + 2 := by
    rw [hhdef, Real.sq_sqrt (div_pos hn hD).le, div_mul_cancel₀ _ hD.ne']
  let t : Fin (r + 2) → ℝ := fun i => h * (model r k R i - S / ((r : ℝ) + 2))
  have h0 : ∑ i, t i = 0 := by
    simp only [t]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have h1 : ∑ i, t i ^ 2 = 1 := by
    have e : ∀ i, t i ^ 2 = h ^ 2 * (model r k R i ^ 2 - 2 * (S / ((r : ℝ) + 2)) * model r k R i +
        (S / ((r : ℝ) + 2)) ^ 2) := fun i => by
      simp only [t]
      ring
    simp_rw [e]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hS, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← hm] at hh2
    field_simp
    linear_combination hh2
  have hg : ∀ i : Fin (r + 1), t i.succ - t i.castSucc = h * (if i = k then R else 1) := fun i => by
    rw [← model_gap]
    simp only [t]
    ring
  obtain ⟨F, hF, ht⟩ := CenteredCodimTwoProof.exists_frame_of_spacing t h0 h1
  have hne : ∀ i : Fin (r + 1), i ≠ k → t i.succ - t i.castSucc = h := fun i hi => by
    rw [hg, if_neg hi, mul_one]
  have hk : t k.succ - t k.castSucc = R * h := by rw [hg, if_pos rfl, mul_comm]
  refine ⟨F, hF, t, h, ht, hh, hne, hk, (CenteredCodimTwoProof.gapBound_eq_iff F t ht hh (fun i => ?_) ?_ k hk).mpr hne⟩
  · rw [hg]
    split_ifs
    · nlinarith
    · rw [mul_one]
  · have : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨i, hi⟩ := exists_ne k
    exact ⟨i, hne i hi⟩

end CenteredCodimTwoProof
