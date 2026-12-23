import TieCount.Release
import BalanceLaw.Nonvacuous

/-!
Every hypothesis bundle of `TieCount/Release.lean` is satisfied by an explicit frame; the free bound is attained at
`r = 2`, `n = 8`; and the numerical hypotheses cannot be dropped (explicit counterexamples).
-/
namespace TieCount.Nonvacuous
open Matrix BalanceLaw TieCount

local notation "F23" => BalanceLaw.Nonvacuous.F23
local notation "C23" => BalanceLaw.Nonvacuous.C23

variable {𝕂 : Type*} [RCLike 𝕂] {r n : ℕ}

/-! ### `covered`, `free_bound`, `two_rows_local_max`: the real 2 × 3 frame with all squared minors `1/3` -/

/-- Hypotheses of `covered` and `free_bound` at `r = 2`, `n = 3`. -/
theorem free_hypotheses : F23 ∈ parseval ℝ 2 3 ∧ 0 < least F23 ∧ ∃ w, Balanced F23 w :=
  ⟨BalanceLaw.Nonvacuous.balance_hypotheses.1, BalanceLaw.Nonvacuous.leverage_hypotheses⟩

example : ∃ w : (Fin 2 ↪o Fin 3) → ℝ, (∀ i, ∃ c ∈ support w, i ∈ Set.range c) ∧ 2 * 3 ≤ 2 * ((support w).ncard + 1) := by
  obtain ⟨h1, h2, w, hb⟩ := free_hypotheses
  exact ⟨w, Release.covered F23 w h1 (by norm_num) h2 hb, Release.free_bound F23 w h1 (by norm_num) h2 hb⟩

/-- Hypotheses of `two_rows_local_max` at `n = 3`. -/
theorem local_max_hypotheses : F23 ∈ parseval ℝ 2 3 ∧ 0 < least F23 ∧ IsLocalMaxOn least (parseval ℝ 2 3) F23 :=
  BalanceLaw.Nonvacuous.balance_hypotheses

theorem least_F23 : least F23 = 1 / 3 :=
  (BalanceLaw.Nonvacuous.least_of_flat BalanceLaw.Nonvacuous.F23_parseval BalanceLaw.Nonvacuous.minor_F23).2

/-- The formula of `two_rows_local_max` gives the known value at `n = 3`. -/
theorem value_three : 4 / ((3 : ℕ) : ℝ) ^ 2 * Real.sin (Real.pi / (3 : ℕ)) ^ 2 = 1 / 3 := by
  obtain ⟨h1, h2, h3⟩ := local_max_hypotheses
  rw [← (Release.two_rows_local_max le_rfl F23 h1 h2 h3).1, least_F23]

/-- All three column sets of `F23` tie. -/
theorem ties_F23 : {c : Fin 2 ↪o Fin 3 | minor F23 c = 1 / 3}.ncard = 3 := by
  obtain ⟨h1, h2, h3⟩ := local_max_hypotheses
  have := (Release.two_rows_local_max le_rfl F23 h1 h2 h3).2
  rwa [least_F23] at this

/-! ### `free_bound_compl`: one row, `(1, 1, 1)/√3` -/

noncomputable def F13 : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ _ => 1 / √3

theorem F13_entry (i : Fin 1) (j : Fin 3) : F13 i j * F13 i j = 1 / 3 := by
  change 1 / √3 * (1 / √3) = 1 / 3
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num), one_mul]

theorem F13_parseval : F13 * F13ᴴ = 1 := by
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, star_trivial, F13_entry, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Matrix.one_apply_eq]
  norm_num

theorem minor_F13 (c : Fin 1 ↪o Fin 3) : minor F13 c = 1 / 3 := by
  rw [minor, Matrix.det_fin_one, Matrix.submatrix_apply, Real.norm_eq_abs, sq_abs, sq, F13_entry]

theorem F13_max : IsLocalMaxOn least (parseval ℝ 1 3) F13 :=
  BalanceLaw.Nonvacuous.isLocalMaxOn_of_flat F13_parseval minor_F13 subset_rfl

/-- Hypotheses of `free_bound_compl` at `r = 1`, `n = 3`. -/
theorem compl_hypotheses : F13 ∈ parseval ℝ 1 3 ∧ 1 + 1 < 3 ∧ 0 < least F13 ∧ ∃ w, Balanced F13 w := by
  have hp := (BalanceLaw.Nonvacuous.least_of_flat F13_parseval minor_F13).1
  exact ⟨F13_parseval, by norm_num, hp, BalanceLaw.Release.exists_balanced_of_isLocalMaxOn F13 F13_parseval hp F13_max⟩

/-! ### `closed_bound`: the complex 2 × 3 frame with rows `(1, 1, 1)/√3`, `(1, ω, ω̄)/√3` -/

/-- Hypotheses of `closed_bound` at `r = 2`, `n = 3`. -/
theorem closed_hypotheses : C23 ∈ closedParseval ℂ 2 3 ∧ 0 < least C23 ∧ ∃ w, IsTieWeight C23 w ∧
    ∀ v : Fin 3 → ℂ, (C23ᴴ * C23) *ᵥ v = v → ∑ i, v i = 0 → average C23 w *ᵥ v = v := by
  obtain ⟨h1, h2, h3⟩ := BalanceLaw.Nonvacuous.closed_hypotheses
  exact ⟨h1, h2, BalanceLaw.Release.exists_closed_balance C23 h1 h2 h3⟩

/-! ### `leaves_on_one_set`, and `free_bound` with equality: the complex 2 × 8 frame of two poles and a hexagon -/

/-- A sixth root of unity. -/
noncomputable def ζ : ℂ := ⟨1 / 2, √3 / 2⟩

theorem ζ_sq : ζ * ζ = ζ - 1 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [ζ] <;> nlinarith

theorem ζ_star : star ζ = 1 - ζ := by
  apply Complex.ext
  · simp [ζ]; norm_num
  · simp [ζ]

noncomputable def s7 : ℂ := ((1 / √7 : ℝ) : ℂ)

theorem s7_sq : s7 * s7 = 1 / 7 := by
  have h : √7 * √7 = 7 := Real.mul_self_sqrt (by norm_num)
  rw [s7, ← Complex.ofReal_mul, div_mul_div_comm, h]
  norm_num

theorem s7_star : star s7 = s7 := Complex.conj_ofReal _

/-- The columns of the frame times `√7`: `(1,0)`, `(0,1)` and `(1, ζ^j)`, `j < 6`. -/
noncomputable def H28 : Matrix (Fin 2) (Fin 8) ℂ :=
  !![1, 0, 1, 1, 1, 1, 1, 1; 0, 1, 1, ζ, ζ - 1, -1, -ζ, 1 - ζ]

noncomputable def F28 : Matrix (Fin 2) (Fin 8) ℂ := s7 • H28

/-- The seven weighted sets: the pair of poles and the six edges of the hexagon. -/
def edge (k : Fin 7) : Fin 2 ↪o Fin 8 :=
  OrderEmbedding.ofStrictMono ![![0, 2, 3, 4, 5, 6, 2] k, ![1, 3, 4, 5, 6, 7, 7] k] (by revert k; decide)

noncomputable def w28 (c : Fin 2 ↪o Fin 8) : ℝ := by
  classical exact if c ∈ Set.range edge then 1 / 7 else 0

theorem edge_inj : Function.Injective edge := by
  have h : ∀ a b : Fin 7, (![0, 2, 3, 4, 5, 6, 2] a : Fin 8) = ![0, 2, 3, 4, 5, 6, 2] b →
      (![1, 3, 4, 5, 6, 7, 7] a : Fin 8) = ![1, 3, 4, 5, 6, 7, 7] b → a = b := by decide
  intro a b hab
  exact h a b (DFunLike.congr_fun hab 0) (DFunLike.congr_fun hab 1)

theorem w28_edge (k : Fin 7) : w28 (edge k) = 1 / 7 := by
  rw [w28, if_pos ⟨k, rfl⟩]

theorem sum_w28 {M : Type*} [AddCommMonoid M] (f : ℝ → (Fin 2 ↪o Fin 8) → M) (h0 : ∀ c, f 0 c = 0) :
    ∑ c, f (w28 c) c = ∑ k, f (1 / 7) (edge k) := by
  classical
  have h1 : ∑ k, f (1 / 7) (edge k) = ∑ c ∈ Finset.univ.map ⟨edge, edge_inj⟩, f (w28 c) c := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun k _ => by rw [Function.Embedding.coeFn_mk, w28_edge]
  rw [h1]
  refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_).symm
  rw [w28, if_neg fun ⟨k, hk⟩ => hc (Finset.mem_map.2 ⟨k, Finset.mem_univ _, hk⟩), h0]

theorem H28_gram : H28 * H28ᴴ = (7 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 := ζ_sq
  have h2 := ζ_star
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_eight]
  fin_cases i <;> fin_cases j <;>
    simp only [H28, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.smul_apply, Matrix.one_apply, star_sub, star_neg, star_one, star_zero,
      h2, Fin.zero_eta, Fin.mk_one, Fin.isValue, smul_eq_mul, if_true, reduceIte, one_ne_zero, zero_ne_one] <;>
    first | ring1 | linear_combination (-4 : ℂ) * h1

theorem F28_parseval : F28 * F28ᴴ = 1 := by
  rw [F28, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, H28_gram, s7_star, smul_smul, smul_smul]
  rw [show s7 * s7 * 7 = 1 by linear_combination 7 * s7_sq, one_smul]

/-- The two by two determinant of columns `i`, `j` of `H28`. -/
noncomputable def D28 (i j : Fin 8) : ℂ := H28 0 i * H28 1 j - H28 0 j * H28 1 i

theorem minor_F28 (c : Fin 2 ↪o Fin 8) : minor F28 c = 1 / 49 * Complex.normSq (D28 (c 0) (c 1)) := by
  have h7 : ‖s7‖ ^ 2 = 1 / 7 := by
    rw [sq, ← norm_mul, s7_sq]; norm_num
  have : (F28.submatrix id c).det = s7 * s7 * D28 (c 0) (c 1) := by
    rw [Matrix.det_fin_two, D28]
    simp only [F28, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, id_eq]
    ring
  rw [minor, this, norm_mul, norm_mul, mul_pow, mul_pow, h7, Complex.normSq_eq_norm_sq]
  norm_num

/-- `|x + yζ|² = x² + xy + y²`. -/
theorem normSq_eis (x y : ℝ) (z : ℂ) (h : z = x + y * ζ) : Complex.normSq z = x ^ 2 + x * y + y ^ 2 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  subst h
  rw [Complex.normSq_apply]
  simp [ζ]
  linear_combination (y ^ 2 / 4) * h3

/-- Integer coordinates of `H28`: first row `p`, second row `a + b ζ`. -/
def p : Fin 8 → ℤ := ![1, 0, 1, 1, 1, 1, 1, 1]
def a : Fin 8 → ℤ := ![0, 1, 1, 0, -1, -1, 0, 1]
def b : Fin 8 → ℤ := ![0, 0, 0, 1, 1, 0, -1, -1]

theorem H28_fst (j : Fin 8) : H28 0 j = p j := by fin_cases j <;> simp [H28, p]

theorem H28_snd (j : Fin 8) : H28 1 j = a j + b j * ζ := by
  fin_cases j <;> simp [H28, a, b] <;> ring

theorem D28_normSq (i j : Fin 8) : Complex.normSq (D28 i j) =
    (((p i * a j - p j * a i) ^ 2 + (p i * a j - p j * a i) * (p i * b j - p j * b i) + (p i * b j - p j * b i) ^ 2 : ℤ) : ℝ) := by
  rw [normSq_eis ((p i * a j - p j * a i : ℤ) : ℝ) ((p i * b j - p j * b i : ℤ) : ℝ)]
  · push_cast; ring
  · rw [D28, H28_fst, H28_fst, H28_snd, H28_snd]; push_cast; ring

theorem D28_ge (i j : Fin 8) (hij : i < j) : 1 ≤ Complex.normSq (D28 i j) := by
  have h : ∀ i j : Fin 8, i < j → 1 ≤ (p i * a j - p j * a i) ^ 2 + (p i * a j - p j * a i) * (p i * b j - p j * b i) +
      (p i * b j - p j * b i) ^ 2 := by decide
  rw [D28_normSq]
  exact_mod_cast h i j hij

theorem D28_edge (k : Fin 7) : Complex.normSq (D28 (edge k 0) (edge k 1)) = 1 := by
  have h : ∀ k : Fin 7, (p (edge k 0) * a (edge k 1) - p (edge k 1) * a (edge k 0)) ^ 2 +
      (p (edge k 0) * a (edge k 1) - p (edge k 1) * a (edge k 0)) * (p (edge k 0) * b (edge k 1) - p (edge k 1) * b (edge k 0)) +
      (p (edge k 0) * b (edge k 1) - p (edge k 1) * b (edge k 0)) ^ 2 = 1 := by decide
  rw [D28_normSq]
  exact_mod_cast h k

theorem least_F28 : least F28 = 1 / 49 := by
  apply le_antisymm
  · have := BalanceLaw.Proof.least_le F28 (edge 0)
    rwa [minor_F28, D28_edge, mul_one] at this
  · have : Nonempty (Fin 2 ↪o Fin 8) := ⟨edge 0⟩
    refine le_ciInf fun c => ?_
    rw [minor_F28]
    have := D28_ge (c 0) (c 1) (c.strictMono (by decide))
    linarith

/-- Inverses of the seven weighted blocks of `H28`. -/
noncomputable def inv28 (k : Fin 7) : Matrix (Fin 2) (Fin 2) ℂ :=
  (![1, -ζ, -1, ζ - 1, ζ, 1, ζ - 1] k : ℂ) •
    !![H28 1 (edge k 1), -H28 0 (edge k 1); -H28 1 (edge k 0), H28 0 (edge k 0)]

theorem D28_unit (k : Fin 7) : (![1, -ζ, -1, ζ - 1, ζ, 1, ζ - 1] k : ℂ) * D28 (edge k 0) (edge k 1) = 1 := by
  have h1 := ζ_sq
  fin_cases k <;> simp [D28, H28, edge] <;>
    first
    | done
    | ring1
    | linear_combination h1
    | linear_combination -h1

theorem F28_inv (k : Fin 7) : (F28.submatrix id (edge k))⁻¹ = (7 * s7) • inv28 k := by
  apply Matrix.inv_eq_right_inv
  have hu := D28_unit k
  rw [D28] at hu
  have e : F28.submatrix id (edge k) * ((7 * s7) • inv28 k) = (7 * (s7 * s7)) • ((H28.submatrix id (edge k)) * inv28 k) := by
    have h : F28.submatrix id (edge k) = s7 • H28.submatrix id (edge k) := rfl
    rw [h, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring
  rw [e, s7_sq, show (7 : ℂ) * (1 / 7) = 1 by norm_num, one_smul]
  ext i j
  rw [inv28, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [-Fin.isValue] <;>
    first | linear_combination hu | (right; ring1)

theorem w28_tie : IsTieWeight F28 w28 := by
  refine ⟨fun c => ?_, ?_, fun c hc => ?_⟩
  · rw [w28]; split_ifs <;> norm_num
  · rw [sum_w28 (fun x _ => x) fun _ => rfl]
    simp
  · have : c ∈ Set.range edge := by
      by_contra h
      exact hc (by rw [w28, if_neg h])
    obtain ⟨k, rfl⟩ := this
    rw [minor_F28, D28_edge, least_F28, mul_one]

theorem w28_balanced : Balanced F28 w28 := by
  refine ⟨w28_tie, ?_⟩
  have key : ∑ k, (1 : Matrix (Fin 8) (Fin 8) ℂ).submatrix id (edge k) * inv28 k = H28ᴴ := by
    have h1 := ζ_sq
    have h2 := ζ_star
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.submatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_seven, edge, inv28, H28, Matrix.one_apply, h2] <;>
      first
      | done
      | ring1
      | linear_combination h1
      | linear_combination -h1
      | linear_combination 2 * h1
      | linear_combination -2 * h1
  rw [average, sum_w28 (fun x c => (RCLike.ofReal x : ℂ) • oblique F28 c) fun c => by simp]
  have e : ∀ k, (RCLike.ofReal (1 / 7 : ℝ) : ℂ) • oblique F28 (edge k) =
      s7 • ((1 : Matrix (Fin 8) (Fin 8) ℂ).submatrix id (edge k) * inv28 k * F28) := by
    intro k
    rw [oblique, F28_inv, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    have h7 : (RCLike.ofReal (1 / 7 : ℝ) : ℂ) = 1 / 7 := by simp
    rw [h7]
    ring
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.smul_sum, ← Matrix.sum_mul, key]
  rw [F28, Matrix.conjTranspose_smul, s7_star, Matrix.smul_mul]

theorem support_w28 : support w28 = Set.range edge := by
  ext c
  constructor
  · intro hc
    by_contra h
    exact hc (by rw [w28, if_neg h])
  · rintro ⟨k, rfl⟩
    change w28 (edge k) ≠ 0
    rw [w28_edge]; norm_num

/-- The two poles are leaves on the pair of poles. -/
theorem poles_are_leaves : IsLeaf w28 0 (edge 0) ∧ IsLeaf w28 1 (edge 0) := by
  have h : ∀ i : Fin 8, i = 0 ∨ i = 1 → ∀ k : Fin 7, (edge k 0 = i ∨ edge k 1 = i) → k = 0 := by decide
  have h' : ∀ i : Fin 8, i = 0 ∨ i = 1 → IsLeaf w28 i (edge 0) := by
    intro i hi
    refine ⟨by rw [support_w28]; exact ⟨0, rfl⟩, ?_, ?_⟩
    · rcases hi with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · intro d hd hid
      rw [support_w28] at hd
      obtain ⟨k, rfl⟩ := hd
      rw [Proof.range_two] at hid
      rw [h i hi k (hid.imp Eq.symm Eq.symm)]
  exact ⟨h' 0 (Or.inl rfl), h' 1 (Or.inr rfl)⟩

/-- Hypotheses of `leaves_on_one_set` (and of `free_bound`) at `r = 2 < n = 8`. -/
theorem leaf_hypotheses : F28 ∈ parseval ℂ 2 8 ∧ 0 < least F28 ∧ Balanced F28 w28 ∧ IsLeaf w28 0 (edge 0) ∧
    IsLeaf w28 1 (edge 0) :=
  ⟨F28_parseval, by rw [least_F28]; norm_num, w28_balanced, poles_are_leaves⟩

/-- `free_bound` is attained: seven weighted ties at `r = 2`, `n = 8`. -/
theorem free_bound_attained : (support w28).ncard = 7 ∧ 2 * 8 = 2 * ((support w28).ncard + 1) := by
  have h : (support w28).ncard = 7 := by
    rw [support_w28, ← Set.image_univ, Set.ncard_image_of_injective _ edge_inj, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  exact ⟨h, by rw [h]⟩

/-! ### The numerical hypotheses cannot be dropped -/

theorem ncard_le (r n : ℕ) (w : (Fin r ↪o Fin n) → ℝ) : (support w).ncard ≤ n.choose r := by
  classical
  have h1 : (support w).ncard ≤ Fintype.card (Fin r ↪o Fin n) := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  refine h1.trans ?_
  have h2 := Fintype.card_of_bijective (BalanceLaw.Proof.cols_bijective (r := r) (n := n))
  rw [← h2]
  simp [RectangularCB.ColSet]

/-- `free_bound` and `leaves_on_one_set` fail for one row (`1 < r` is needed). -/
theorem one_row_fails : ∃ w, F13 ∈ parseval ℝ 1 3 ∧ 0 < least F13 ∧ Balanced F13 w ∧
    ¬ 2 * 3 ≤ 1 * ((support w).ncard + 1) := by
  obtain ⟨h1, -, h2, w, hb⟩ := compl_hypotheses
  refine ⟨w, h1, h2, hb, fun h => ?_⟩
  have := ncard_le 1 3 w
  rw [show Nat.choose 3 1 = 3 from rfl] at this
  omega

/-- `free_bound_compl` fails for `n = r + 1` (`r + 1 < n` is needed). -/
theorem corank_one_fails : ∃ w, F23 ∈ parseval ℝ 2 3 ∧ 0 < least F23 ∧ Balanced F23 w ∧
    ¬ 2 * 3 ≤ (3 - 2) * ((support w).ncard + 1) := by
  obtain ⟨h1, h2, w, hb⟩ := free_hypotheses
  refine ⟨w, h1, h2, hb, fun h => ?_⟩
  have := ncard_le 2 3 w
  rw [show Nat.choose 3 2 = 3 from rfl] at this
  omega

/-- `two_rows_local_max` fails for `n = 2` (`3 ≤ n` is needed): there is only one column set. -/
theorem two_columns_fail : ∃ F : Matrix (Fin 2) (Fin 2) ℝ, F ∈ parseval ℝ 2 2 ∧ 0 < least F ∧
    IsLocalMaxOn least (parseval ℝ 2 2) F ∧ {c | minor F c = least F}.ncard ≠ 2 := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1ᴴ = 1 := by simp
  have huniq : ∀ c d : Fin 2 ↪o Fin 2, c = d := fun c d => by
    have h2 := Fintype.card_of_bijective (BalanceLaw.Proof.cols_bijective (r := 2) (n := 2))
    have h3 : Fintype.card (Fin 2 ↪o Fin 2) ≤ 1 := by rw [← h2]; simp [RectangularCB.ColSet]
    exact Fintype.card_le_one_iff.1 h3 c d
  have hm : ∀ c : Fin 2 ↪o Fin 2, minor (1 : Matrix (Fin 2) (Fin 2) ℝ) c = 1 := by
    intro c
    have hs := BalanceLaw.Proof.sum_minor (1 : Matrix (Fin 2) (Fin 2) ℝ) h1
    rwa [Finset.sum_eq_single c (fun d _ hd => absurd (huniq d c) hd) fun h => absurd (Finset.mem_univ c) h] at hs
  refine ⟨1, h1, (BalanceLaw.Nonvacuous.least_of_flat h1 hm).1,
    BalanceLaw.Nonvacuous.isLocalMaxOn_of_flat h1 hm subset_rfl, ?_⟩
  have : {c | minor (1 : Matrix (Fin 2) (Fin 2) ℝ) c = least (1 : Matrix (Fin 2) (Fin 2) ℝ)}.ncard ≤ 1 :=
    (Set.ncard_le_one_iff (Set.toFinite _)).2 fun {c d} _ _ => huniq c d
  omega

/-- `closed_bound` fails for one row (`1 < r` is needed): then no nonzero `v` is left to test. -/
theorem closed_one_row_fails : ∃ w, F13 ∈ closedParseval ℝ 1 3 ∧ 0 < least F13 ∧ IsTieWeight F13 w ∧
    (∀ v : Fin 3 → ℝ, (F13ᴴ * F13) *ᵥ v = v → ∑ i, v i = 0 → average F13 w *ᵥ v = v) ∧
    ¬ 2 * (3 - 1) ≤ (2 * 1 - 1) * (support w).ncard := by
  classical
  obtain ⟨hp, hl⟩ := BalanceLaw.Nonvacuous.least_of_flat F13_parseval minor_F13
  have hP : ∀ i j, (F13ᴴ * F13) i j = 1 / 3 := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    exact F13_entry 0 i
  obtain ⟨c0⟩ : Nonempty (Fin 1 ↪o Fin 3) := ⟨OrderEmbedding.ofStrictMono (fun _ => 0) (Subsingleton.strictMono _)⟩
  refine ⟨Pi.single c0 1, ⟨F13_parseval, ?_⟩, hp, ⟨?_, by simp, fun c _ => by rw [minor_F13, hl]⟩, ?_, ?_⟩
  · ext i
    simp only [Matrix.mulVec, dotProduct, hP, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  · intro c
    by_cases h : c = c0
    · subst h; simp
    · simp [h]
  · intro v hv hs
    have : v = 0 := by
      rw [← hv]
      ext i
      simp only [Matrix.mulVec, dotProduct, hP, ← Finset.mul_sum, hs, mul_zero, Pi.zero_apply]
    rw [this, Matrix.mulVec_zero]
  · have : (support (Pi.single c0 1 : (Fin 1 ↪o Fin 3) → ℝ)).ncard ≤ 1 := by
      refine (Set.ncard_le_one_iff (Set.toFinite _)).2 fun {c d} hc hd => ?_
      have h : ∀ e : Fin 1 ↪o Fin 3, (Pi.single c0 1 : (Fin 1 ↪o Fin 3) → ℝ) e ≠ 0 → e = c0 := fun e he => by
        by_contra hne
        exact he (Pi.single_eq_of_ne hne _)
      rw [h c hc, h d hd]
    omega

end TieCount.Nonvacuous
