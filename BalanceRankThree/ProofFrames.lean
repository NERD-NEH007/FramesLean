import BalanceRankThree.Statement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
The two concrete frames. A column triple `c` is handled through its values `c 0 < c 1 < c 2`, so facts about all twenty
triples are decided over the integers. The six ties are the explicit embeddings `tie k`. Only the pinned definitions and
the pinned `Fintype` instance are used; none of the pinned theorems.
-/
namespace BalanceRankThree.Pf
open Matrix

/-! ### Minors as integers -/

/-- The integer entries of `hexFrame`. -/
def hexZ : Matrix (Fin 3) (Fin 6) ℤ := !![1, 1, 1, 1, 1, 1; 0, 1, 2, 2, 1, 0; 0, 0, 1, 2, 2, 1]

/-- The integer entries of `intFrame`. -/
def intZ : Matrix (Fin 3) (Fin 6) ℤ := !![0, 0, 5, 5, 8, -8; 5, 5, 8, -8, 0, 0; 8, -8, 0, 0, 5, 5]

theorem hexFrame_eq : hexFrame = hexZ.map (Int.cast : ℤ → ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hexFrame, hexZ]

theorem intFrame_eq : intFrame = intZ.map (Int.cast : ℤ → ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [intFrame, intZ]

/-- The `3 × 3` minor on the columns `a, b, c`, written out. -/
def detZ (Z : Matrix (Fin 3) (Fin 6) ℤ) (a b c : Fin 6) : ℤ :=
  Z 0 a * Z 1 b * Z 2 c - Z 0 a * Z 1 c * Z 2 b - Z 0 b * Z 1 a * Z 2 c + Z 0 b * Z 1 c * Z 2 a
    + Z 0 c * Z 1 a * Z 2 b - Z 0 c * Z 1 b * Z 2 a

theorem minor_map (Z : Matrix (Fin 3) (Fin 6) ℤ) (c : Fin 3 ↪o Fin 6) :
    minor (Z.map (Int.cast : ℤ → ℝ)) c = ((detZ Z (c 0) (c 1) (c 2) ^ 2 : ℤ) : ℝ) := by
  rw [minor, Real.norm_eq_abs, sq_abs, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Matrix.map_apply, id_eq, detZ]
  push_cast
  ring

theorem lt01 (c : Fin 3 ↪o Fin 6) : c 0 < c 1 := c.strictMono (by decide)
theorem lt12 (c : Fin 3 ↪o Fin 6) : c 1 < c 2 := c.strictMono (by decide)

theorem cols_eq (c : Fin 3 ↪o Fin 6) : cols c = {c 0, c 1, c 2} := by
  ext x
  simp only [cols, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Finset.mem_insert,
    Finset.mem_singleton, eq_comm (b := x)]
  simp

/-- The embedding with values `a < b < c`. -/
def emb (a b c : Fin 6) (h : a < b ∧ b < c) : Fin 3 ↪o Fin 6 :=
  OrderEmbedding.ofStrictMono ![a, b, c] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    exact h.1.trans h.2)

theorem least_eq (F : Matrix (Fin 3) (Fin 6) ℝ) (m : ℝ) (c₀ : Fin 3 ↪o Fin 6) (h0 : minor F c₀ = m)
    (h : ∀ c, m ≤ minor F c) : least F = m := by
  have : Nonempty (Fin 3 ↪o Fin 6) := ⟨c₀⟩
  exact le_antisymm ((ciInf_le ⟨m, by rintro _ ⟨c, rfl⟩; exact h c⟩ c₀).trans_eq h0) (le_ciInf h)

/-! ### The ties of `hexFrame` -/

theorem hex_facts : ∀ a b c : Fin 6, a < b → b < c → 1 ≤ detZ hexZ a b c ^ 2 ∧
    (detZ hexZ a b c ^ 2 = 1 ↔ ({a, b, c} : Finset (Fin 6)) ∈ consec) := by decide

/-- First, second and third column of the six ties. -/
def T : Fin 6 → Fin 3 → Fin 6 := ![![0, 1, 2], ![1, 2, 3], ![2, 3, 4], ![3, 4, 5], ![0, 4, 5], ![0, 1, 5]]

theorem T_lt : ∀ k, T k 0 < T k 1 ∧ T k 1 < T k 2 := by decide

/-- The six ties as embeddings. -/
def tie (k : Fin 6) : Fin 3 ↪o Fin 6 := emb (T k 0) (T k 1) (T k 2) (T_lt k)

theorem tie_apply (k : Fin 6) (s : Fin 3) : tie k s = T k s := by
  fin_cases s <;> rfl

theorem consec_facts : ∀ a b c : Fin 6, a < b → b < c → ({a, b, c} : Finset (Fin 6)) ∈ consec →
    ∃ k, T k 0 = a ∧ T k 1 = b ∧ T k 2 = c := by decide

theorem T_mem : ∀ k, ({T k 0, T k 1, T k 2} : Finset (Fin 6)) ∈ consec := by decide

theorem T_inj : ∀ k l, (∀ s, T k s = T l s) → k = l := by decide

theorem tie_injective : Function.Injective tie := fun k l h =>
  T_inj k l fun s => by rw [← tie_apply, ← tie_apply, h]

theorem cols_tie (k : Fin 6) : cols (tie k) ∈ consec := by
  rw [cols_eq, tie_apply, tie_apply, tie_apply]; exact T_mem k

theorem exists_tie (c : Fin 3 ↪o Fin 6) (h : cols c ∈ consec) : ∃ k, tie k = c := by
  rw [cols_eq] at h
  obtain ⟨k, h0, h1, h2⟩ := consec_facts _ _ _ (lt01 c) (lt12 c) h
  refine ⟨k, DFunLike.ext _ _ fun s => ?_⟩
  rw [tie_apply]
  fin_cases s
  exacts [h0, h1, h2]

theorem minor_hex (c : Fin 3 ↪o Fin 6) : minor hexFrame c = ((detZ hexZ (c 0) (c 1) (c 2) ^ 2 : ℤ) : ℝ) := by
  rw [hexFrame_eq, minor_map]

theorem one_le_minor_hex (c : Fin 3 ↪o Fin 6) : 1 ≤ minor hexFrame c := by
  rw [minor_hex]; exact_mod_cast (hex_facts _ _ _ (lt01 c) (lt12 c)).1

theorem minor_hex_eq_one (c : Fin 3 ↪o Fin 6) : minor hexFrame c = 1 ↔ cols c ∈ consec := by
  rw [minor_hex, cols_eq, ← (hex_facts _ _ _ (lt01 c) (lt12 c)).2]; exact_mod_cast Iff.rfl

theorem least_hex : least hexFrame = 1 :=
  least_eq _ _ (tie 0) ((minor_hex_eq_one _).2 (cols_tie 0)) one_le_minor_hex

theorem ties_hex (c : Fin 3 ↪o Fin 6) : minor hexFrame c = least hexFrame ↔ cols c ∈ consec := by
  rw [least_hex, minor_hex_eq_one]

/-! ### Gram matrices -/

theorem gram_map (Z : Matrix (Fin 3) (Fin 6) ℤ) :
    Z.map (Int.cast : ℤ → ℝ) * (Z.map (Int.cast : ℤ → ℝ))ᴴ = (Z * Zᵀ).map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

theorem det_map (S : Matrix (Fin 3) (Fin 3) ℤ) : (S.map (Int.cast : ℤ → ℝ)).det = ((S.det : ℤ) : ℝ) :=
  (Int.cast_det S).symm

theorem det_gram_hex : (hexFrame * hexFrameᴴ).det = 72 := by
  have h : (hexZ * hexZᵀ).det = 72 := by decide
  rw [hexFrame_eq, gram_map, det_map, h]; norm_num

theorem share_hex : leastShare hexFrame = 1 / 72 := by
  rw [leastShare, least_hex, det_gram_hex]

/-! ### The better frame -/

theorem int_facts : ∀ a b c : Fin 6, a < b → b < c → 149769 ≤ detZ intZ a b c ^ 2 := by decide

theorem minor_int (c : Fin 3 ↪o Fin 6) : minor intFrame c = ((detZ intZ (c 0) (c 1) (c 2) ^ 2 : ℤ) : ℝ) := by
  rw [intFrame_eq, minor_map]

theorem least_int : least intFrame = 149769 := by
  refine least_eq _ _ (emb 0 2 5 (by decide)) ?_ fun c => ?_
  · have h : detZ intZ 0 2 5 ^ 2 = 149769 := by decide
    have h' : minor intFrame (emb 0 2 5 (by decide)) = ((detZ intZ 0 2 5 ^ 2 : ℤ) : ℝ) := minor_int _
    rw [h', h]; norm_num
  · rw [minor_int]; exact_mod_cast int_facts _ _ _ (lt01 c) (lt12 c)

theorem det_gram_int : (intFrame * intFrameᴴ).det = 5639752 := by
  have h : (intZ * intZᵀ).det = 5639752 := by decide
  rw [intFrame_eq, gram_map, det_map, h]; norm_num

theorem share_int : leastShare intFrame = 149769 / 5639752 := by
  rw [leastShare, least_int, det_gram_int]

/-! ### Balance -/

/-- The inverses of the six tied `3 × 3` blocks. -/
def invZ : Fin 6 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![!![1, -1, 1; 0, 1, -2; 0, 0, 1], !![2, -1, 0; -2, 2, -1; 1, -1, 1], !![2, 0, -1; -3, 1, 1; 2, -1, 0],
    !![1, 1, -1; -2, -1, 2; 2, 0, -1], !![1, 1, -1; 0, 1, 0; 0, -2, 1], !![1, -1, -1; 0, 1, 0; 0, 0, 1]]

theorem invZ_mul : ∀ k, invZ k * hexZ.submatrix id (T k) = 1 := by decide

/-- The six oblique projections, with integer entries. -/
def oblZ (k : Fin 6) : Matrix (Fin 6) (Fin 6) ℤ := (1 : Matrix (Fin 6) (Fin 6) ℤ).submatrix id (T k) * invZ k * hexZ

/-- Six times the inverse Gram matrix of `hexFrame`. -/
def gramInvZ : Matrix (Fin 3) (Fin 3) ℤ := !![3, -1, -1; -1, 2, -1; -1, -1, 2]

/-- Six times the orthogonal projection onto the row space of `hexFrame`. -/
def projZ : Matrix (Fin 6) (Fin 6) ℤ := hexZᵀ * gramInvZ * hexZ

theorem map_mul_real {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℤ) (B : Matrix (Fin m) (Fin n) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

theorem map_one_real {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem oblique_tie (k : Fin 6) : oblique hexFrame (tie k) = (oblZ k).map (Int.cast : ℤ → ℝ) := by
  have hT : ⇑(tie k) = T k := funext (tie_apply k)
  have h : (hexFrame.submatrix id (tie k))⁻¹ = (invZ k).map (Int.cast : ℤ → ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hT, hexFrame_eq, Matrix.submatrix_map, ← map_mul_real, invZ_mul, map_one_real]
  rw [oblique, h, hT, oblZ, map_mul_real, map_mul_real, ← hexFrame_eq, ← Matrix.submatrix_map, map_one_real]

theorem proj_hex : proj hexFrame = (1 / 6 : ℝ) • projZ.map (Int.cast : ℤ → ℝ) := by
  have h : gramInvZ * (hexZ * hexZᵀ) = (6 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by decide
  have h' : (hexFrame * hexFrameᴴ)⁻¹ = (1 / 6 : ℝ) • gramInvZ.map (Int.cast : ℤ → ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, hexFrame_eq, gram_map, ← map_mul_real, h]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> norm_num
  have ht : hexFrameᴴ = (hexZᵀ).map (Int.cast : ℤ → ℝ) := by
    rw [hexFrame_eq]; ext i j; simp
  rw [proj, h', ht, projZ, map_mul_real, map_mul_real, ← hexFrame_eq, Matrix.mul_smul, Matrix.smul_mul]

/-- A sum over all triples of a function that vanishes off the ties. -/
theorem sum_ties {M : Type*} [AddCommMonoid M] (f : (Fin 3 ↪o Fin 6) → M) (h : ∀ c, cols c ∉ consec → f c = 0) :
    ∑ c, f c = ∑ k, f (tie k) :=
  (Fintype.sum_of_injective tie tie_injective (fun k => f (tie k)) f
    (fun c hc => h c fun h' => hc (exists_tie c h')) fun _ => rfl).symm

theorem average_hex (w : (Fin 3 ↪o Fin 6) → ℝ) (h : ∀ c, cols c ∉ consec → w c = 0) (i j : Fin 6) :
    average hexFrame w i j = ∑ k, w (tie k) * ((oblZ k i j : ℤ) : ℝ) := by
  have h1 : average hexFrame w = ∑ c, w c • oblique hexFrame c := rfl
  rw [h1, sum_ties _ fun c hc => by rw [h c hc, zero_smul], Matrix.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by
    rw [oblique_tie, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

theorem proj_hex_apply (i j : Fin 6) : proj hexFrame i j = 1 / 6 * ((projZ i j : ℤ) : ℝ) := by
  rw [proj_hex, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

theorem hexWeight_tie (k : Fin 6) : hexWeight (tie k) = 1 / 6 := if_pos (cols_tie k)

theorem hexWeight_off (c : Fin 3 ↪o Fin 6) (h : cols c ∉ consec) : hexWeight c = 0 := if_neg h

theorem oblZ_add : oblZ 0 + oblZ 1 + oblZ 2 + oblZ 3 + oblZ 4 + oblZ 5 = projZ := by decide

theorem oblZ_sum (i j : Fin 6) : ∑ k, oblZ k i j = projZ i j := by
  rw [Fin.sum_univ_six, ← oblZ_add]; rfl

theorem balanced_hex : GBalanced hexFrame hexWeight := by
  refine ⟨⟨fun c => ?_, ?_, fun c hc => ?_⟩, ?_⟩
  · rw [hexWeight]; split_ifs <;> norm_num
  · rw [sum_ties _ hexWeight_off]; simp only [hexWeight_tie]; norm_num
  · exact (ties_hex c).2 (by_contra fun h => hc (hexWeight_off c h))
  · ext i j
    rw [average_hex _ hexWeight_off, proj_hex_apply, ← oblZ_sum]
    simp only [hexWeight_tie]
    rw [← Finset.mul_sum, Int.cast_sum]

/-- The entries `(0,0), (0,1), (0,2), (1,0), (2,0), (3,0)` of the six oblique projections. -/
theorem oblZ_entries :
    (oblZ 0 0 0 = 1 ∧ oblZ 1 0 0 = 0 ∧ oblZ 2 0 0 = 0 ∧ oblZ 3 0 0 = 0 ∧ oblZ 4 0 0 = 1 ∧ oblZ 5 0 0 = 1) ∧
    (oblZ 0 0 1 = 0 ∧ oblZ 1 0 1 = 0 ∧ oblZ 2 0 1 = 0 ∧ oblZ 3 0 1 = 0 ∧ oblZ 4 0 1 = 2 ∧ oblZ 5 0 1 = 0) ∧
    (oblZ 0 0 2 = 0 ∧ oblZ 1 0 2 = 0 ∧ oblZ 2 0 2 = 0 ∧ oblZ 3 0 2 = 0 ∧ oblZ 4 0 2 = 2 ∧ oblZ 5 0 2 = -2) ∧
    (oblZ 0 1 0 = 0 ∧ oblZ 1 1 0 = 2 ∧ oblZ 2 1 0 = 0 ∧ oblZ 3 1 0 = 0 ∧ oblZ 4 1 0 = 0 ∧ oblZ 5 1 0 = 0) ∧
    (oblZ 0 2 0 = 0 ∧ oblZ 1 2 0 = -2 ∧ oblZ 2 2 0 = 2 ∧ oblZ 3 2 0 = 0 ∧ oblZ 4 2 0 = 0 ∧ oblZ 5 2 0 = 0) ∧
    (oblZ 0 3 0 = 0 ∧ oblZ 1 3 0 = 1 ∧ oblZ 2 3 0 = -3 ∧ oblZ 3 3 0 = 1 ∧ oblZ 4 3 0 = 0 ∧ oblZ 5 3 0 = 0) := by decide

/-- The same entries of six times `proj hexFrame`. -/
theorem projZ_entries : projZ 0 0 = 3 ∧ projZ 0 1 = 2 ∧ projZ 0 2 = 0 ∧ projZ 1 0 = 2 ∧ projZ 2 0 = 0 ∧
    projZ 3 0 = -1 := by decide

theorem weight_unique (w : (Fin 3 ↪o Fin 6) → ℝ) (hw : GBalanced hexFrame w) : w = hexWeight := by
  obtain ⟨⟨_, _, hs⟩, hb⟩ := hw
  have h0 : ∀ c, cols c ∉ consec → w c = 0 := fun c hc => by_contra fun h => hc ((ties_hex c).1 (hs c h))
  have e : ∀ i j, ∑ k, w (tie k) * ((oblZ k i j : ℤ) : ℝ) = 1 / 6 * ((projZ i j : ℤ) : ℝ) := fun i j => by
    rw [← average_hex w h0, hb, proj_hex_apply]
  have e1 := e 0 0
  have e2 := e 0 1
  have e3 := e 0 2
  have e4 := e 1 0
  have e5 := e 2 0
  have e6 := e 3 0
  simp only [Fin.sum_univ_six, oblZ_entries, projZ_entries] at e1 e2 e3 e4 e5 e6
  norm_num at e1 e2 e3 e4 e5 e6
  have a4 : w (tie 4) = 1 / 6 := by linarith
  have a5 : w (tie 5) = 1 / 6 := by linarith
  have a0 : w (tie 0) = 1 / 6 := by linarith
  have a1 : w (tie 1) = 1 / 6 := by linarith
  have a2 : w (tie 2) = 1 / 6 := by linarith
  have a3 : w (tie 3) = 1 / 6 := by linarith
  have hk : ∀ k, w (tie k) = 1 / 6 := by
    intro k
    fin_cases k
    exacts [a0, a1, a2, a3, a4, a5]
  funext c
  by_cases hc : cols c ∈ consec
  · obtain ⟨k, rfl⟩ := exists_tie c hc
    rw [hk, hexWeight_tie]
  · rw [h0 c hc, hexWeight_off c hc]

end BalanceRankThree.Pf
