import FrameDeletion.Hypotheses

/-! Controls for `FrameDeletion`: the three asked for, and refutations for the remaining hypotheses. -/
namespace FrameDeletion.Controls
open FrameDeletion (minorSq total least share delete)
open FrameDeletion.Hypotheses (least_nonneg share_eq_zero)

variable {N : ℕ}

/-! ### One row: the minors are the entries -/

/-- One column, as an embedding of `Fin 1`. -/
def col (j : Fin N) : Fin 1 ↪o Fin N := OrderEmbedding.ofStrictMono (fun _ => j) (Subsingleton.strictMono _)

/-- The column sets of a one-row matrix are its columns. -/
def colEquiv : (Fin 1 ↪o Fin N) ≃ Fin N where
  toFun c := c 0
  invFun := col
  left_inv c := RelEmbedding.ext fun a => congrArg c (Subsingleton.elim 0 a)
  right_inv _ := rfl

theorem minorSq_row (F : Matrix (Fin 1) (Fin N) ℝ) (c : Fin 1 ↪o Fin N) : minorSq F c = F 0 (colEquiv c) ^ 2 := by
  rw [minorSq, Matrix.det_fin_one]; rfl

theorem total_row (F : Matrix (Fin 1) (Fin N) ℝ) : total F = ∑ j, F 0 j ^ 2 :=
  Fintype.sum_equiv colEquiv _ _ (minorSq_row F)

/-- The least minor is `m` if `m` is attained and is a lower bound. -/
theorem least_row {F : Matrix (Fin 1) (Fin N) ℝ} {m : ℝ} (j : Fin N) (hj : F 0 j ^ 2 = m) (h : ∀ i, m ≤ F 0 i ^ 2) :
    least F = m := by
  have : Nonempty (Fin 1 ↪o Fin N) := ⟨col j⟩
  refine le_antisymm ?_ (le_ciInf fun c => ?_)
  · rw [← hj]
    exact (FrameDeletionProof.least_le F (col j)).trans (minorSq_row F _).le
  · rw [minorSq_row]; exact h _

/-! ### Control 1: `inv_share_ge` needs nonzero minors -/

/-- One row with a zero entry. -/
def zeroRow : Matrix (Fin 1) (Fin 3) ℝ := !![0, 1, 1]

theorem zeroRow_share : share zeroRow = 0 := by
  rw [share, least_row (m := 0) 0 (by simp [zeroRow]) (fun i => sq_nonneg _), zero_div]

theorem zeroRow_delete_zero : share (delete zeroRow 0) = 1 / 2 := by
  have h : ∀ j, delete zeroRow 0 0 j = 1 := by intro j; fin_cases j <;> rfl
  rw [share, least_row (m := 1) 0 (by rw [h]; norm_num) (fun i => by rw [h]; norm_num), total_row]
  simp [h]

theorem zeroRow_delete_one : share (delete zeroRow 1) = 0 := by
  have h : delete zeroRow 1 0 0 = 0 := rfl
  rw [share, least_row (m := 0) 0 (by rw [h]; norm_num) (fun i => sq_nonneg _), zero_div]

theorem zeroRow_delete_two : share (delete zeroRow 2) = 0 := by
  have h : delete zeroRow 2 0 0 = 0 := rfl
  rw [share, least_row (m := 0) 0 (by rw [h]; norm_num) (fun i => sq_nonneg _), zero_div]

theorem zeroRow_left : (∑ i, 1 / share (delete zeroRow i)) / (((2 : ℕ) : ℝ) + 1 - ((1 : ℕ) : ℝ)) = 1 := by
  rw [Fin.sum_univ_three, zeroRow_delete_zero, zeroRow_delete_one, zeroRow_delete_two]; norm_num

/-- `inv_share_ge` without `hF` is false. -/
theorem inv_share_ge_needs_minors : ¬ ∀ (k n : ℕ), k ≤ n → ∀ F : Matrix (Fin k) (Fin (n + 1)) ℝ,
    (∑ i, 1 / share (delete F i)) / ((n : ℝ) + 1 - k) ≤ 1 / share F := by
  intro h
  have h := h 1 2 (by norm_num) zeroRow
  rw [zeroRow_left, zeroRow_share] at h
  norm_num at h

/-- `inv_share_ge_of_le` without `hF` is false. -/
theorem inv_share_ge_of_le_needs_minors : ¬ ∀ (k n : ℕ), k ≤ n → ∀ (F : Matrix (Fin k) (Fin (n + 1)) ℝ) (v : Fin (n + 1) → ℝ),
    (∀ i, share (delete F i) ≤ v i) → (∑ i, 1 / v i) / ((n : ℝ) + 1 - k) ≤ 1 / share F :=
  fun h => inv_share_ge_needs_minors fun k n hk F => h k n hk F _ fun _ => le_rfl

/-! ### Control 2: `least_le_least_delete` needs `k ≤ n` -/

/-- One entry. -/
def oneEntry : Matrix (Fin 1) (Fin 1) ℝ := !![1]

theorem oneEntry_minor (i : Fin 1) : oneEntry 0 i = 1 := by fin_cases i; rfl

theorem oneEntry_least : least oneEntry = 1 :=
  least_row 0 (by rw [oneEntry_minor]; norm_num) (fun i => by rw [oneEntry_minor]; norm_num)

theorem oneEntry_delete_least : least (delete (n := 0) oneEntry 0) = 0 :=
  FrameDeletion.Hypotheses.least_eq_zero_of_lt (by norm_num) _

theorem oneEntry_share : share oneEntry = 1 := by
  rw [share, oneEntry_least, total_row]; simp [oneEntry_minor]

theorem oneEntry_minors (c : Fin 1 ↪o Fin (0 + 1)) : ((oneEntry : Matrix (Fin 1) (Fin (0 + 1)) ℝ).submatrix id c).det ≠ 0 := by
  rw [Matrix.det_fin_one]
  exact (oneEntry_minor _).trans_ne one_ne_zero

/-- `least_le_least_delete` without `hk` is false. -/
theorem least_le_least_delete_needs_columns : ¬ ∀ (k n : ℕ) (F : Matrix (Fin k) (Fin (n + 1)) ℝ) (i : Fin (n + 1)),
    least F ≤ least (delete F i) := by
  intro h
  have h : least oneEntry ≤ least (delete (n := 0) oneEntry 0) := h 1 0 oneEntry 0
  rw [oneEntry_least, oneEntry_delete_least] at h
  norm_num at h

/-- `share_le_of_le` without `hk` is false: same matrix, `v = 0`. -/
theorem share_le_of_le_needs_columns : ¬ ∀ (k n : ℕ) (F : Matrix (Fin k) (Fin (n + 1)) ℝ),
    (∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0) → ∀ v : ℝ, (∀ i, share (delete F i) ≤ v) →
    share F ≤ ((n : ℝ) + 1 - k) / ((n : ℝ) + 1) * v := by
  intro h
  have h0 : ∀ i, share (delete (n := 0) oneEntry i) ≤ 0 := fun i => by
    rw [share, FrameDeletion.Hypotheses.least_eq_zero_of_lt (by norm_num), zero_div]
  have h : share oneEntry ≤ _ := h 1 0 oneEntry oneEntry_minors 0 h0
  rw [oneEntry_share, mul_zero] at h
  norm_num at h

/-! ### Control 3: the constant of `share_le_of_le` cannot be lowered -/

/-- One row of ones. -/
def onesRow : Matrix (Fin 1) (Fin 3) ℝ := !![1, 1, 1]

theorem onesRow_apply (j : Fin 3) : onesRow 0 j = 1 := by fin_cases j <;> rfl

/-- `onesRow` meets the hypothesis on the minors. -/
theorem onesRow_minors (c : Fin 1 ↪o Fin (2 + 1)) : ((onesRow : Matrix (Fin 1) (Fin (2 + 1)) ℝ).submatrix id c).det ≠ 0 := by
  rw [Matrix.det_fin_one]
  exact (onesRow_apply _).trans_ne one_ne_zero

theorem onesRow_share : share onesRow = 1 / 3 := by
  rw [share, least_row (m := 1) 0 (by rw [onesRow_apply]; norm_num) (fun i => by rw [onesRow_apply]; norm_num), total_row]
  simp [onesRow_apply]

theorem onesRow_delete_share (i : Fin 3) : share (delete onesRow i) = 1 / 2 := by
  have h : ∀ j, delete onesRow i 0 j = 1 := fun j => onesRow_apply _
  rw [share, least_row (m := 1) 0 (by rw [h]; norm_num) (fun i => by rw [h]; norm_num), total_row]
  simp [h]

/-- Equality in `share_le_of_le` with `v = 1 / 2`. -/
theorem onesRow_equality : share onesRow = (((2 : ℕ) : ℝ) + 1 - ((1 : ℕ) : ℝ)) / (((2 : ℕ) : ℝ) + 1) * (1 / 2) := by
  rw [onesRow_share]; norm_num

/-- Equality in `inv_share_ge`: both sides are `3`. -/
theorem onesRow_rule_equality :
    (∑ i, 1 / share (delete onesRow i)) / (((2 : ℕ) : ℝ) + 1 - ((1 : ℕ) : ℝ)) = 3 ∧ 1 / share onesRow = 3 := by
  simp_rw [onesRow_delete_share, onesRow_share]
  rw [Fin.sum_univ_three]
  norm_num

/-- Equality in `exists_delete_share_ge`, for every deletion. -/
theorem onesRow_exists_equality (i : Fin 3) :
    (((2 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) + 1 - ((1 : ℕ) : ℝ)) * share onesRow = share (delete onesRow i) := by
  rw [onesRow_share, onesRow_delete_share]; norm_num

/-- For `k = 1`, `n = 2`, no constant below `(n + 1 - k) / (n + 1) = 2 / 3` works in `share_le_of_le`. -/
theorem constant_sharp (C : ℝ) (h : ∀ F : Matrix (Fin 1) (Fin (2 + 1)) ℝ,
    (∀ c : Fin 1 ↪o Fin (2 + 1), (F.submatrix id c).det ≠ 0) → ∀ v : ℝ, (∀ i, share (delete F i) ≤ v) → share F ≤ C * v) :
    2 / 3 ≤ C := by
  have h := h onesRow onesRow_minors (1 / 2) fun i => (onesRow_delete_share i).le
  rw [onesRow_share] at h
  linarith

/-! ### Added: `share_pos` needs both hypotheses, `inv_share_ge_three` needs nonzero minors -/

theorem share_pos_needs_minors : ¬ ∀ (k n : ℕ), k ≤ n + 1 → ∀ F : Matrix (Fin k) (Fin (n + 1)) ℝ, 0 < share F := fun h =>
  (h 1 2 (by norm_num) zeroRow).ne' zeroRow_share

theorem share_pos_needs_columns : ¬ ∀ (k n : ℕ) (F : Matrix (Fin k) (Fin (n + 1)) ℝ),
    (∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0) → 0 < share F := by
  intro h
  refine (h 2 0 0 fun c => absurd (FrameDeletionProof.emb_le c) (by norm_num)).ne' ?_
  rw [share, FrameDeletion.Hypotheses.least_eq_zero_of_lt (by norm_num), zero_div]

/-- The columns `e₁, e₂, e₃, e₁`. -/
def repeated : Matrix (Fin 3) (Fin 4) ℝ := !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0]

theorem repeated_share : share repeated = 0 := by
  refine share_eq_zero fun h => h (Fin.succAboveOrderEmb 1) ?_
  refine Matrix.det_eq_zero_of_row_eq_zero 1 fun j => ?_
  fin_cases j <;> rfl

theorem repeated_delete_minors (c : Fin 3 ↪o Fin 3) : ((delete repeated 3).submatrix id c).det ≠ 0 := by
  have h : delete repeated 3 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h1 : c 0 < c 1 := c.strictMono (by decide)
  have h2 : c 1 < c 2 := c.strictMono (by decide)
  have h3 := (c 2).isLt
  rw [Fin.lt_def] at h1 h2
  have hc : c = RelEmbedding.refl _ := RelEmbedding.ext fun a => Fin.ext (by
    fin_cases a
    · change (c 0).val = 0; omega
    · change (c 1).val = 1; omega
    · change (c 2).val = 2; omega)
  rw [h, hc]
  exact (Matrix.det_one (n := Fin 3) (R := ℝ)).trans_ne one_ne_zero

theorem inv_share_ge_three_needs_minors : ¬ ∀ (n : ℕ), 3 ≤ n → ∀ F : Matrix (Fin 3) (Fin (n + 1)) ℝ,
    (∑ i, 1 / share (delete F i)) / ((n : ℝ) - 2) ≤ 1 / share F := by
  intro h
  have h := h 3 le_rfl repeated
  have h1 : 0 < ∑ i, 1 / share (delete repeated i) :=
    Finset.sum_pos' (fun i _ => one_div_nonneg.2 (FrameDeletion.Hypotheses.share_nonneg _))
      ⟨3, Finset.mem_univ _, one_div_pos.2 (FrameDeletionProof.positive_share le_rfl repeated_delete_minors)⟩
  rw [repeated_share, div_zero] at h
  exact absurd h (not_le.2 (div_pos h1 (by norm_num)))

end FrameDeletion.Controls
