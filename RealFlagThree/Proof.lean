import RealFlagThree.Statement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Proofs of the nine statements pinned in `RealFlagThree/Statement.lean`. Only the pinned definitions are used; every
proved version carries the suffix `_proved`, so no bare name can resolve to a pinned theorem.

Route: `minorIdentity_proved` turns `coord U σ` into `U (σ 0) 0 ^ 2 * U (σ 2) 2 ^ 2` (`coord_eq`). The six
inequalities `1 / 16 ≤ coord U σ` then force the equality case (`core`, `eqCase_proved`), and the bound
`existsLe_proved` follows from the equality case by contradiction.
-/
namespace RealFlagThree.Proof
open Matrix

/-! ### Finite facts on `Fin 3` and its permutations -/

theorem three_cases : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨
    (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) := by decide

theorem perm_ne (σ : Equiv.Perm (Fin 3)) : σ 0 ≠ σ 1 ∧ σ 0 ≠ σ 2 ∧ σ 1 ≠ σ 2 :=
  ⟨fun h => absurd (σ.injective h) (by decide), fun h => absurd (σ.injective h) (by decide),
    fun h => absurd (σ.injective h) (by decide)⟩

theorem exists_perm : ∀ i j : Fin 3, i ≠ j → ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 2 = j := by decide

theorem ties_iff : ∀ σ : Equiv.Perm (Fin 3), σ 1 = 2 ↔ σ = tieA ∨ σ = tieB := by
  unfold tieA tieB
  decide

theorem card_middle : ∀ k : Fin 3,
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ 1 = k).card = 2 := by decide

/-! ### Orthogonality, read off entrywise -/

theorem col_orth {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ orthogonalGroup (Fin 3) ℝ) (i j : Fin 3) :
    U 0 i * U 0 j + U 1 i * U 1 j + U 2 i * U 2 j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hU) i) j
  simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_eq_conjTranspose, Matrix.one_apply] using h

theorem mem_of_cols {U : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ i j, U 0 i * U 0 j + U 1 i * U 1 j + U 2 i * U 2 j = if i = j then 1 else 0) :
    U ∈ orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_eq_conjTranspose, Matrix.one_apply] using h i j

/-! ### 1: the reduction -/

theorem adj_entry {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ orthogonalGroup (Fin 3) ℝ) (c : Fin 3) :
    U.adjugate 2 c ^ 2 = U c 2 ^ 2 := by
  have h : U * Uᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hU
  have hd : U.det * U.det = 1 := by
    have := congrArg Matrix.det h
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have ha : U.adjugate = U.det • Uᵀ := by
    calc U.adjugate = U.adjugate * (U * Uᵀ) := by rw [h, Matrix.mul_one]
      _ = (U.adjugate * U) * Uᵀ := by rw [Matrix.mul_assoc]
      _ = U.det • Uᵀ := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have he : U.adjugate 2 c = U.det * U c 2 := by
    rw [ha]; simp [Matrix.smul_apply, Matrix.transpose_apply]
  rw [he]
  linear_combination U c 2 ^ 2 * hd

theorem minorIdentity_proved (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ orthogonalGroup (Fin 3) ℝ)
    (σ : Equiv.Perm (Fin 3)) :
    (U (σ 0) 0 * U (σ 1) 1 - U (σ 1) 0 * U (σ 0) 1) ^ 2 = U (σ 2) 2 ^ 2 := by
  have h0 := adj_entry hU 0
  have h1 := adj_entry hU 1
  have h2 := adj_entry hU 2
  rw [Matrix.adjugate_fin_three] at h0 h1 h2
  simp at h0 h1 h2
  obtain ⟨h01, h02, h12⟩ := perm_ne σ
  rcases three_cases _ _ _ h01 h02 h12 with
    ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c]
  · linear_combination h2
  · linear_combination h1
  · linear_combination h2
  · linear_combination h0
  · linear_combination h1
  · linear_combination h0

theorem coord_eq {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ orthogonalGroup (Fin 3) ℝ)
    (σ : Equiv.Perm (Fin 3)) : coord U σ = U (σ 0) 0 ^ 2 * U (σ 2) 2 ^ 2 := by
  unfold coord
  rw [minorIdentity_proved U hU σ]

/-! ### 2: the equality case on six real numbers -/

theorem core_pos {xi xj xk zi zj zk : ℝ} (hx : xi ^ 2 + xj ^ 2 + xk ^ 2 = 1) (hz : zi ^ 2 + zj ^ 2 + zk ^ 2 = 1)
    (ho : xi * zi + xj * zj + xk * zk = 0) (h1 : 1 / 16 ≤ xi ^ 2 * zj ^ 2) (h2 : 1 / 16 ≤ xj ^ 2 * zi ^ 2)
    (hi : 0 < xi * zi) (hj : 0 < xj * zj) :
    (xk ^ 2 = 1 / 2 ∧ zk ^ 2 = 1 / 2) ∧ (xi ^ 2 = 1 / 4 ∧ zi ^ 2 = 1 / 4) ∧ (xj ^ 2 = 1 / 4 ∧ zj ^ 2 = 1 / 4) := by
  have hp : 0 < (xi * zi) * (xj * zj) := mul_pos hi hj
  have hq : 1 / 256 ≤ ((xi * zi) * (xj * zj)) ^ 2 := by
    have e : ((xi * zi) * (xj * zj)) ^ 2 = (xi ^ 2 * zj ^ 2) * (xj ^ 2 * zi ^ 2) := by ring
    rw [e]
    calc (1 : ℝ) / 256 = 1 / 16 * (1 / 16) := by norm_num
      _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (le_trans (by norm_num) h1)
  have hr : 1 / 16 ≤ (xi * zi) * (xj * zj) := by
    by_contra hc
    have := pow_lt_pow_left₀ (not_le.1 hc) hp.le two_ne_zero
    linarith
  have hS : (xi - zi) ^ 2 + (xj - zj) ^ 2 + (xk + zk) ^ 2 = 2 - 4 * (xi * zi + xj * zj) := by
    linear_combination hx + hz + 2 * ho
  have hle : xi * zi + xj * zj ≤ 1 / 2 := by
    linarith [sq_nonneg (xi - zi), sq_nonneg (xj - zj), sq_nonneg (xk + zk)]
  have hge : 1 / 2 ≤ xi * zi + xj * zj := by
    by_contra hc
    have := pow_lt_pow_left₀ (not_le.1 hc) (add_pos hi hj).le two_ne_zero
    have e : (xi * zi + xj * zj) ^ 2 = (xi * zi - xj * zj) ^ 2 + 4 * ((xi * zi) * (xj * zj)) := by ring
    linarith [sq_nonneg (xi * zi - xj * zj)]
  have hsum : xi * zi + xj * zj = 1 / 2 := le_antisymm hle hge
  have hd : xi * zi - xj * zj = 0 := by
    have : (xi * zi - xj * zj) ^ 2 ≤ 0 := by
      have e : (xi * zi - xj * zj) ^ 2 = (xi * zi + xj * zj) ^ 2 - 4 * ((xi * zi) * (xj * zj)) := by ring
      rw [e, hsum]; linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
  have hsi : xi * zi = 1 / 4 := by linarith
  have hsj : xj * zj = 1 / 4 := by linarith
  have hS0 : (xi - zi) ^ 2 + (xj - zj) ^ 2 + (xk + zk) ^ 2 = 0 := by rw [hS, hsum]; norm_num
  have e1 : xi - zi = 0 := pow_eq_zero_iff (two_ne_zero) |>.1
    (by linarith [sq_nonneg (xi - zi), sq_nonneg (xj - zj), sq_nonneg (xk + zk)])
  have e2 : xj - zj = 0 := pow_eq_zero_iff (two_ne_zero) |>.1
    (by linarith [sq_nonneg (xi - zi), sq_nonneg (xj - zj), sq_nonneg (xk + zk)])
  have hxi : xi ^ 2 = 1 / 4 := by linear_combination hsi + xi * e1
  have hzi : zi ^ 2 = 1 / 4 := by linear_combination hsi - zi * e1
  have hxj : xj ^ 2 = 1 / 4 := by linear_combination hsj + xj * e2
  have hzj : zj ^ 2 = 1 / 4 := by linear_combination hsj - zj * e2
  exact ⟨⟨by linarith, by linarith⟩, ⟨hxi, hzi⟩, ⟨hxj, hzj⟩⟩

theorem core {xi xj xk zi zj zk : ℝ} (hx : xi ^ 2 + xj ^ 2 + xk ^ 2 = 1) (hz : zi ^ 2 + zj ^ 2 + zk ^ 2 = 1)
    (ho : xi * zi + xj * zj + xk * zk = 0) (h1 : 1 / 16 ≤ xi ^ 2 * zj ^ 2) (h2 : 1 / 16 ≤ xj ^ 2 * zi ^ 2)
    (hs : 0 < (xi * zi) * (xj * zj)) :
    (xk ^ 2 = 1 / 2 ∧ zk ^ 2 = 1 / 2) ∧ (xi ^ 2 = 1 / 4 ∧ zi ^ 2 = 1 / 4) ∧ (xj ^ 2 = 1 / 4 ∧ zj ^ 2 = 1 / 4) := by
  rcases mul_pos_iff.1 hs with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact core_pos hx hz ho h1 h2 hi hj
  · have := core_pos (xi := xi) (xj := xj) (xk := xk) (zi := -zi) (zj := -zj) (zk := -zk) hx
      (by linarith [neg_sq zi, neg_sq zj, neg_sq zk]) (by linarith) (by rwa [neg_sq]) (by rwa [neg_sq])
      (by linarith) (by linarith)
    simpa only [neg_sq] using this

/-- At a maximizer the squared first and last columns are one same permutation of `(1/4, 1/4, 1/2)`. -/
theorem eqCase_proved (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ orthogonalGroup (Fin 3) ℝ)
    (hmax : ∀ σ : Equiv.Perm (Fin 3), 1 / 16 ≤ coord U σ) :
    ∃ k : Fin 3, U k 0 ^ 2 = 1 / 2 ∧ U k 2 ^ 2 = 1 / 2 ∧
      ∀ i, i ≠ k → U i 0 ^ 2 = 1 / 4 ∧ U i 2 ^ 2 = 1 / 4 := by
  have hc : ∀ i j : Fin 3, i ≠ j → 1 / 16 ≤ U i 0 ^ 2 * U j 2 ^ 2 := by
    intro i j hij
    obtain ⟨σ, h0, h2⟩ := exists_perm i j hij
    have := hmax σ
    rwa [coord_eq hU, h0, h2] at this
  have h01 := hc 0 1 (by decide)
  have h10 := hc 1 0 (by decide)
  have h02 := hc 0 2 (by decide)
  have h20 := hc 2 0 (by decide)
  have h12 := hc 1 2 (by decide)
  have h21 := hc 2 1 (by decide)
  have hx : U 0 0 * U 0 0 + U 1 0 * U 1 0 + U 2 0 * U 2 0 = 1 := by simpa using col_orth hU 0 0
  have hz : U 0 2 * U 0 2 + U 1 2 * U 1 2 + U 2 2 * U 2 2 = 1 := by simpa using col_orth hU 2 2
  have ho : U 0 0 * U 0 2 + U 1 0 * U 1 2 + U 2 0 * U 2 2 = 0 := by simpa using col_orth hU 0 2
  have case2 : ∀ i : Fin 3, i ≠ 2 → i = 0 ∨ i = 1 := by decide
  have case1 : ∀ i : Fin 3, i ≠ 1 → i = 0 ∨ i = 2 := by decide
  have case0 : ∀ i : Fin 3, i ≠ 0 → i = 1 ∨ i = 2 := by decide
  by_cases p01 : 0 < (U 0 0 * U 0 2) * (U 1 0 * U 1 2)
  · obtain ⟨hk, hi, hj⟩ := core (xk := U 2 0) (zk := U 2 2) (by linarith) (by linarith) ho h01 h10 p01
    exact ⟨2, hk.1, hk.2, fun i hne => by rcases case2 i hne with rfl | rfl <;> assumption⟩
  by_cases p02 : 0 < (U 0 0 * U 0 2) * (U 2 0 * U 2 2)
  · obtain ⟨hk, hi, hj⟩ := core (xk := U 1 0) (zk := U 1 2) (by linarith) (by linarith) (by linarith) h02 h20 p02
    exact ⟨1, hk.1, hk.2, fun i hne => by rcases case1 i hne with rfl | rfl <;> assumption⟩
  have p12 : 0 < (U 1 0 * U 1 2) * (U 2 0 * U 2 2) := by
    have n01 : (U 0 0 * U 0 2) * (U 1 0 * U 1 2) ≠ 0 := by
      intro h
      have : (U 0 0 ^ 2 * U 1 2 ^ 2) * (U 1 0 ^ 2 * U 0 2 ^ 2) = 0 := by
        linear_combination (U 0 0 * U 0 2) * (U 1 0 * U 1 2) * h
      have := mul_pos (lt_of_lt_of_le (by norm_num) h01) (lt_of_lt_of_le (by norm_num) h10)
      linarith
    have n02 : (U 0 0 * U 0 2) * (U 2 0 * U 2 2) ≠ 0 := by
      intro h
      have : (U 0 0 ^ 2 * U 2 2 ^ 2) * (U 2 0 ^ 2 * U 0 2 ^ 2) = 0 := by
        linear_combination (U 0 0 * U 0 2) * (U 2 0 * U 2 2) * h
      have := mul_pos (lt_of_lt_of_le (by norm_num) h02) (lt_of_lt_of_le (by norm_num) h20)
      linarith
    have hm := mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 p01) n01) (lt_of_le_of_ne (not_lt.1 p02) n02)
    have e : (U 0 0 * U 0 2) * (U 1 0 * U 1 2) * ((U 0 0 * U 0 2) * (U 2 0 * U 2 2)) =
        (U 0 0 * U 0 2) ^ 2 * ((U 1 0 * U 1 2) * (U 2 0 * U 2 2)) := by ring
    rw [e] at hm
    by_contra hn
    exact absurd hm (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.1 hn)))
  obtain ⟨hk, hi, hj⟩ := core (xk := U 0 0) (zk := U 0 2) (by linarith) (by linarith) (by linarith) h12 h21 p12
  exact ⟨0, hk.1, hk.2, fun i hne => by rcases case0 i hne with rfl | rfl <;> assumption⟩

/-- With squared columns a permutation of `(1/4, 1/4, 1/2)`, the coordinate is `1/16` or `1/8`, by `σ 1`. -/
theorem coord_of_pattern {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ orthogonalGroup (Fin 3) ℝ) {k : Fin 3}
    (h0 : U k 0 ^ 2 = 1 / 2) (h2 : U k 2 ^ 2 = 1 / 2)
    (h : ∀ i, i ≠ k → U i 0 ^ 2 = 1 / 4 ∧ U i 2 ^ 2 = 1 / 4) (σ : Equiv.Perm (Fin 3)) :
    coord U σ = if σ 1 = k then 1 / 16 else 1 / 8 := by
  rw [coord_eq hU]
  obtain ⟨h01, h02, h12⟩ := perm_ne σ
  split_ifs with hk
  · subst hk
    rw [(h _ h01).1, (h _ h12.symm).2]; norm_num
  · have third : ∀ a b c k : Fin 3, a ≠ b → a ≠ c → b ≠ c → b ≠ k → a = k ∨ c = k := by decide
    rcases third _ _ _ k h01 h02 h12 hk with e | e
    · have hne : σ 2 ≠ k := fun h' => h02 (e.trans h'.symm)
      rw [(h _ hne).2, e, h0]; norm_num
    · have hne : σ 0 ≠ k := fun h' => h02 (h'.trans e.symm)
      rw [(h _ hne).1, e, h2]; norm_num

/-! ### 3: the bound and the value -/

theorem existsLe_proved (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ orthogonalGroup (Fin 3) ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), coord U σ ≤ 1 / 16 := by
  by_contra hcon
  have hlt : ∀ σ, 1 / 16 < coord U σ := fun σ => not_le.1 fun h => hcon ⟨σ, h⟩
  obtain ⟨k, h0, h2, h⟩ := eqCase_proved U hU fun σ => (hlt σ).le
  have hk : ∃ σ : Equiv.Perm (Fin 3), σ 1 = k := ⟨Equiv.swap 1 k, Equiv.swap_apply_left 1 k⟩
  obtain ⟨σ, hσ⟩ := hk
  have := hlt σ
  rw [coord_of_pattern hU h0 h2 h, if_pos hσ] at this
  exact lt_irrefl _ this

theorem inv_sqrt_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem witnessMem_proved : witness ∈ orthogonalGroup (Fin 3) ℝ := by
  have h := inv_sqrt_sq
  apply mem_of_cols
  intro i j
  unfold witness
  generalize (Real.sqrt 2)⁻¹ = r at h
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem witness_pattern : witness 2 0 ^ 2 = 1 / 2 ∧ witness 2 2 ^ 2 = 1 / 2 ∧
    ∀ i, i ≠ 2 → witness i 0 ^ 2 = 1 / 4 ∧ witness i 2 ^ 2 = 1 / 4 := by
  have h := inv_sqrt_sq
  have case2 : ∀ i : Fin 3, i ≠ 2 → i = 0 ∨ i = 1 := by decide
  unfold witness
  generalize (Real.sqrt 2)⁻¹ = r at h
  refine ⟨by simp; linarith, by simp; linarith, fun i hi => ?_⟩
  rcases case2 i hi with rfl | rfl <;> constructor <;> simp <;> norm_num

theorem coord_witness (σ : Equiv.Perm (Fin 3)) : coord witness σ = if σ 1 = 2 then 1 / 16 else 1 / 8 :=
  coord_of_pattern witnessMem_proved witness_pattern.1 witness_pattern.2.1 witness_pattern.2.2 σ

theorem witnessTies_proved :
    (∀ σ : Equiv.Perm (Fin 3), 1 / 16 ≤ coord witness σ) ∧
      {σ : Equiv.Perm (Fin 3) | coord witness σ = 1 / 16} = {tieA, tieB} := by
  constructor
  · intro σ
    rw [coord_witness]
    split_ifs <;> norm_num
  · ext σ
    rw [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ← ties_iff, coord_witness]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun h' => absurd h' (by norm_num), fun h' => absurd h' h⟩

theorem value_proved :
    IsGreatest {m : ℝ | ∃ U ∈ orthogonalGroup (Fin 3) ℝ, ∀ σ : Equiv.Perm (Fin 3), m ≤ coord U σ} (1 / 16) := by
  refine ⟨⟨witness, witnessMem_proved, witnessTies_proved.1⟩, ?_⟩
  rintro m ⟨U, hU, h⟩
  obtain ⟨σ, hσ⟩ := existsLe_proved U hU
  exact (h σ).trans hσ

/-! ### 4: the number of ties -/

theorem maxTwoTies_proved (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ orthogonalGroup (Fin 3) ℝ)
    (hmax : ∀ σ : Equiv.Perm (Fin 3), 1 / 16 ≤ coord U σ) :
    {σ : Equiv.Perm (Fin 3) | coord U σ = 1 / 16}.ncard = 2 := by
  obtain ⟨k, h0, h2, h⟩ := eqCase_proved U hU hmax
  have hset : {σ : Equiv.Perm (Fin 3) | coord U σ = 1 / 16} =
      ↑(Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ 1 = k) := by
    ext σ
    rw [Set.mem_ofPred_eq, coord_of_pattern hU h0 h2 h, Finset.mem_coe, Finset.mem_filter]
    split_ifs with hk
    · exact ⟨fun _ => ⟨Finset.mem_univ _, hk⟩, fun _ => rfl⟩
    · exact ⟨fun h' => absurd h' (by norm_num), fun h' => absurd h'.2 hk⟩
  rw [hset, Set.ncard_coe_finset, card_middle k]

/-! ### 5: the product of the two tied coordinates -/

theorem gapPointMem_proved :
    gapPoint ∈ orthogonalGroup (Fin 3) ℝ ∧ coord gapPoint tieA * coord gapPoint tieB = 1 / 16 := by
  have h := inv_sqrt_sq
  constructor
  · apply mem_of_cols
    intro i j
    unfold gapPoint
    generalize (Real.sqrt 2)⁻¹ = r at h
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · have a0 : tieA 0 = 0 := by decide
    have a1 : tieA 1 = 2 := by decide
    have b0 : tieB 0 = 1 := by decide
    have b1 : tieB 1 = 2 := by decide
    unfold coord
    rw [a0, a1, b0, b1]
    unfold gapPoint
    generalize (Real.sqrt 2)⁻¹ = r at h
    have h4 : r ^ 2 = 1 / 2 := by rw [pow_two, h]
    simp [h4]
    norm_num

theorem tie_le {x0 x1 x2 z0 z1 z2 : ℝ} (hx : x0 * x0 + x1 * x1 + x2 * x2 = 1)
    (hz : z0 * z0 + z1 * z1 + z2 * z2 = 1) : ((x0 * z0) * (x1 * z1)) ^ 2 ≤ 1 / 16 := by
  have a1 : x0 * z0 + x1 * z1 ≤ 1 := by nlinarith [sq_nonneg (x0 - z0), sq_nonneg (x1 - z1), sq_nonneg x2, sq_nonneg z2]
  have a2 : -1 ≤ x0 * z0 + x1 * z1 := by
    nlinarith [sq_nonneg (x0 + z0), sq_nonneg (x1 + z1), sq_nonneg x2, sq_nonneg z2]
  have b1 : x0 * z0 - x1 * z1 ≤ 1 := by nlinarith [sq_nonneg (x0 - z0), sq_nonneg (x1 + z1), sq_nonneg x2, sq_nonneg z2]
  have b2 : -1 ≤ x0 * z0 - x1 * z1 := by
    nlinarith [sq_nonneg (x0 + z0), sq_nonneg (x1 - z1), sq_nonneg x2, sq_nonneg z2]
  have u : (x0 * z0) * (x1 * z1) ≤ 1 / 4 := by nlinarith [sq_nonneg (x0 * z0 - x1 * z1)]
  have l : -(1 / 4) ≤ (x0 * z0) * (x1 * z1) := by nlinarith [sq_nonneg (x0 * z0 + x1 * z1)]
  nlinarith

theorem tieProduct_proved :
    IsGreatest {p : ℝ | ∃ U ∈ orthogonalGroup (Fin 3) ℝ, p = coord U tieA * coord U tieB} (1 / 16) := by
  refine ⟨⟨gapPoint, gapPointMem_proved.1, gapPointMem_proved.2.symm⟩, ?_⟩
  rintro p ⟨U, hU, rfl⟩
  have a0 : tieA 0 = 0 := by decide
  have a2 : tieA 2 = 1 := by decide
  have b0 : tieB 0 = 1 := by decide
  have b2 : tieB 2 = 0 := by decide
  have hx : U 0 0 * U 0 0 + U 1 0 * U 1 0 + U 2 0 * U 2 0 = 1 := by simpa using col_orth hU 0 0
  have hz : U 0 2 * U 0 2 + U 1 2 * U 1 2 + U 2 2 * U 2 2 = 1 := by simpa using col_orth hU 2 2
  rw [coord_eq hU, coord_eq hU, a0, a2, b0, b2]
  calc _ = ((U 0 0 * U 0 2) * (U 1 0 * U 1 2)) ^ 2 := by ring
    _ ≤ 1 / 16 := tie_le hx hz

end RealFlagThree.Proof
