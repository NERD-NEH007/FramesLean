import StripErasure.Statement
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-!
First facts about `leastSq`, `sigma` and `Sig`: the quadratic form behind `leastSq`, the least eigenvalue of `colGram`,
existence of Parseval frames, and attainment of the maximum in `Sig`.

Only the definitions of `StripErasure.Statement` are used, never its unproved theorems.
-/
namespace StripErasureProof
open Matrix StripErasure

variable {k d n s : ℕ}

/-- The quadratic form `∑ j ∈ T, ⟨y, f_j⟩²`. -/
noncomputable def quad (F : Matrix (Fin k) (Fin n) ℝ) (T : Finset (Fin n)) (y : Fin k → ℝ) : ℝ :=
  ∑ j ∈ T, (y ⬝ᵥ column F j) ^ 2

theorem quad_nonneg (F : Matrix (Fin k) (Fin n) ℝ) (T : Finset (Fin n)) (y : Fin k → ℝ) : 0 ≤ quad F T y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem quad_mono (F : Matrix (Fin k) (Fin n) ℝ) {S T : Finset (Fin n)} (h : S ⊆ T) (y : Fin k → ℝ) :
    quad F S y ≤ quad F T y :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

theorem quad_smul (F : Matrix (Fin k) (Fin n) ℝ) (T : Finset (Fin n)) (c : ℝ) (y : Fin k → ℝ) :
    quad F T (c • y) = c ^ 2 * quad F T y := by
  simp only [quad, smul_dotProduct, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem dot_self_nonneg (y : Fin k → ℝ) : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem sq_le_dot_self (y : Fin k → ℝ) (i : Fin k) : y i ^ 2 ≤ y ⬝ᵥ y := by
  have h := Finset.single_le_sum (f := fun i => y i * y i) (fun i _ => mul_self_nonneg (y i)) (Finset.mem_univ i)
  rw [sq]; exact h

theorem dot_self_pos {y : Fin k → ℝ} (hy : y ≠ 0) : 0 < y ⬝ᵥ y :=
  lt_of_le_of_ne (dot_self_nonneg y) fun h => hy (dotProduct_self_eq_zero.1 h.symm)

theorem bddBelow_quad (F : Matrix (Fin k) (Fin n) ℝ) (T : Finset (Fin n)) :
    BddBelow (Set.range fun y : {y : Fin k → ℝ // y ⬝ᵥ y = 1} => quad F T y.1) :=
  ⟨0, by rintro _ ⟨y, rfl⟩; exact quad_nonneg F T y.1⟩

theorem least_nonneg (F : Matrix (Fin k) (Fin n) ℝ) (T : Finset (Fin n)) : 0 ≤ leastSq F T :=
  Real.iInf_nonneg fun y => quad_nonneg F T y.1

theorem least_le_unit (F : Matrix (Fin k) (Fin n) ℝ) (T : Finset (Fin n)) {y : Fin k → ℝ} (hy : y ⬝ᵥ y = 1) :
    leastSq F T ≤ quad F T y :=
  ciInf_le (bddBelow_quad F T) ⟨y, hy⟩

theorem least_mul_le (F : Matrix (Fin k) (Fin n) ℝ) (T : Finset (Fin n)) (y : Fin k → ℝ) :
    leastSq F T * (y ⬝ᵥ y) ≤ quad F T y := by
  rcases (dot_self_nonneg y).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact quad_nonneg F T y
  · have h1 : ((√(y ⬝ᵥ y))⁻¹ • y) ⬝ᵥ ((√(y ⬝ᵥ y))⁻¹ • y) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']
    have h2 := least_le_unit F T h1
    rw [quad_smul, inv_pow, Real.sq_sqrt h.le] at h2
    calc leastSq F T * (y ⬝ᵥ y) ≤ (y ⬝ᵥ y)⁻¹ * quad F T y * (y ⬝ᵥ y) := mul_le_mul_of_nonneg_right h2 h.le
      _ = quad F T y := by field_simp

theorem least_le_of (F : Matrix (Fin k) (Fin n) ℝ) (T : Finset (Fin n)) {y : Fin k → ℝ} {c : ℝ} (hy : 1 ≤ y ⬝ᵥ y)
    (h : quad F T y ≤ c) : leastSq F T ≤ c :=
  (le_mul_of_one_le_right (least_nonneg F T) hy).trans ((least_mul_le F T y).trans h)

theorem exists_unit (hk : 1 ≤ k) : ∃ y : Fin k → ℝ, y ⬝ᵥ y = 1 := ⟨Pi.single ⟨0, hk⟩ 1, by simp⟩

theorem le_least (hk : 1 ≤ k) (F : Matrix (Fin k) (Fin n) ℝ) (T : Finset (Fin n)) {c : ℝ}
    (h : ∀ y : Fin k → ℝ, y ⬝ᵥ y = 1 → c ≤ quad F T y) : c ≤ leastSq F T := by
  obtain ⟨y, hy⟩ := exists_unit hk
  have : Nonempty {y : Fin k → ℝ // y ⬝ᵥ y = 1} := ⟨⟨y, hy⟩⟩
  exact le_ciInf fun y => h y.1 y.2

theorem sigma_le (F : Matrix (Fin k) (Fin n) ℝ) {T : Finset (Fin n)} (hT : T.card = s) : sigma s F ≤ leastSq F T :=
  ciInf_le (Set.finite_range fun T : {T : Finset (Fin n) // T.card = s} => leastSq F T.1).bddBelow ⟨T, hT⟩

theorem exists_card_eq (hs : s ≤ n) : ∃ T : Finset (Fin n), T.card = s := by
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := s) (by simpa using hs)
  exact ⟨T, hT⟩

theorem le_sigma (hs : s ≤ n) (F : Matrix (Fin k) (Fin n) ℝ) {c : ℝ}
    (h : ∀ T : Finset (Fin n), T.card = s → c ≤ leastSq F T) : c ≤ sigma s F := by
  obtain ⟨T, hT⟩ := exists_card_eq hs
  have : Nonempty {T : Finset (Fin n) // T.card = s} := ⟨⟨T, hT⟩⟩
  exact le_ciInf fun T => h T.1 T.2

/-! ### Parseval frames -/

theorem vecMul_apply (F : Matrix (Fin k) (Fin n) ℝ) (y : Fin k → ℝ) (j : Fin n) : (y ᵥ* F) j = y ⬝ᵥ column F j := rfl

theorem quad_univ (F : Matrix (Fin k) (Fin n) ℝ) (y : Fin k → ℝ) :
    quad F Finset.univ y = (y ᵥ* F) ⬝ᵥ (y ᵥ* F) :=
  Finset.sum_congr rfl fun j _ => by rw [vecMul_apply, sq]

theorem quad_univ_parseval {F : Matrix (Fin k) (Fin n) ℝ} (hF : F ∈ parseval k n) (y : Fin k → ℝ) :
    quad F Finset.univ y = y ⬝ᵥ y := by
  have hF' : F * Fᵀ = 1 := hF
  rw [quad_univ, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hF', one_mulVec]

theorem row_sum {F : Matrix (Fin k) (Fin n) ℝ} (hF : F ∈ parseval k n) (i : Fin k) : ∑ l, F i l * F i l = 1 := by
  have := congrFun (congrFun (show F * Fᵀ = 1 from hF) i) i
  rwa [one_apply_eq] at this

theorem sum_col {F : Matrix (Fin k) (Fin n) ℝ} (hF : F ∈ parseval k n) :
    ∑ j, column F j ⬝ᵥ column F j = k := by
  calc ∑ j, column F j ⬝ᵥ column F j = ∑ i, ∑ j, F i j * F i j := Finset.sum_comm
    _ = k := by simp [row_sum hF]

theorem least_le_one (hk : 1 ≤ k) {F : Matrix (Fin k) (Fin n) ℝ} (hF : F ∈ parseval k n) (T : Finset (Fin n)) :
    leastSq F T ≤ 1 := by
  obtain ⟨y, hy⟩ := exists_unit hk
  calc leastSq F T ≤ quad F T y := least_le_unit F T hy
    _ ≤ quad F Finset.univ y := quad_mono F (Finset.subset_univ T) y
    _ = 1 := by rw [quad_univ_parseval hF, hy]

theorem sigma_le_one (hk : 1 ≤ k) {F : Matrix (Fin k) (Fin n) ℝ} (hF : F ∈ parseval k n) : sigma s F ≤ 1 := by
  by_cases hs : s ≤ n
  · obtain ⟨T, hT⟩ := exists_card_eq hs
    exact (sigma_le F hT).trans (least_le_one hk hF T)
  · have : IsEmpty {T : Finset (Fin n) // T.card = s} := ⟨fun T => hs <| by
      have := Finset.card_le_univ T.1
      rw [T.2, Fintype.card_fin] at this; exact this⟩
    rw [sigma, Real.iInf_of_isEmpty]; exact zero_le_one

theorem le_Sig (hk : 1 ≤ k) {F : Matrix (Fin k) (Fin n) ℝ} (hF : F ∈ parseval k n) : sigma s F ≤ Sig k n s :=
  le_csSup ⟨1, by rintro _ ⟨G, hG, rfl⟩; exact sigma_le_one hk hG⟩ ⟨F, hF, rfl⟩

theorem Sig_le {c : ℝ} (hc : 0 ≤ c) (h : ∀ F ∈ parseval k n, sigma s F ≤ c) : Sig k n s ≤ c :=
  Real.sSup_le (by rintro _ ⟨F, hF, rfl⟩; exact h F hF) hc

theorem parseval_ne (hkn : k ≤ n) : (parseval k n).Nonempty := by
  refine ⟨(1 : Matrix (Fin n) (Fin n) ℝ).submatrix (Fin.castLE hkn) id, ?_⟩
  change _ * _ = _
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, (Fin.castLE_injective hkn).eq_iff]

/-! ### The least eigenvalue -/

theorem colGram_mulVec (F : Matrix (Fin k) (Fin n) ℝ) (T : Finset (Fin n)) (y v : Fin k → ℝ) :
    v ⬝ᵥ (colGram F T *ᵥ y) = ∑ j ∈ T, (v ⬝ᵥ column F j) * (y ⬝ᵥ column F j) := by
  rw [colGram, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vecMulVec_mulVec, dotProduct_comm (column F j) y]
  simp [dotProduct_smul, mul_comm]

theorem quad_eq (F : Matrix (Fin k) (Fin n) ℝ) (T : Finset (Fin n)) (y : Fin k → ℝ) :
    quad F T y = y ⬝ᵥ (colGram F T *ᵥ y) := by
  rw [colGram_mulVec]; exact Finset.sum_congr rfl fun j _ => sq _

theorem isCompact_unit (k : ℕ) : IsCompact {y : Fin k → ℝ | y ⬝ᵥ y = 1} := by
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : Fin k => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    (isClosed_eq ?_ continuous_const) fun y hy i _ => ?_
  · simp only [dotProduct]; fun_prop
  · have h := sq_le_dot_self y i
    rw [show y ⬝ᵥ y = 1 from hy] at h
    exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h)

theorem exists_least_eq (hk : 1 ≤ k) (F : Matrix (Fin k) (Fin n) ℝ) (T : Finset (Fin n)) :
    ∃ y : Fin k → ℝ, y ⬝ᵥ y = 1 ∧ quad F T y = leastSq F T := by
  have hc : Continuous (quad F T) := by unfold quad; simp only [dotProduct]; fun_prop
  obtain ⟨y, hy, hm⟩ := (isCompact_unit k).exists_isMinOn (exists_unit hk) hc.continuousOn
  exact ⟨y, hy, le_antisymm (le_least hk F T fun v hv => hm hv) (least_le_unit F T hy)⟩

theorem isLeast_eigenvalue (hk : 1 ≤ k) (F : Matrix (Fin k) (Fin n) ℝ) (T : Finset (Fin n)) :
    IsLeast {μ : ℝ | ∃ y : Fin k → ℝ, y ≠ 0 ∧ colGram F T *ᵥ y = μ • y} (leastSq F T) := by
  constructor
  · obtain ⟨y, hy, hq⟩ := exists_least_eq hk F T
    refine ⟨y, by rintro rfl; simp at hy, ?_⟩
    set μ := leastSq F T with hμ
    set u := colGram F T *ᵥ y - μ • y with hu
    have hP : ∀ ε : ℝ, 0 ≤ 2 * ε * (u ⬝ᵥ u) + ε ^ 2 * (quad F T u - μ * (u ⬝ᵥ u)) := fun ε => by
      have h1 := least_mul_le F T (y + ε • u)
      have h2 : quad F T (y + ε • u) = quad F T y + 2 * ε * (u ⬝ᵥ (colGram F T *ᵥ y)) + ε ^ 2 * quad F T u := by
        rw [colGram_mulVec]
        simp only [quad, add_dotProduct, smul_dotProduct, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have h3 : (y + ε • u) ⬝ᵥ (y + ε • u) = 1 + 2 * ε * (u ⬝ᵥ y) + ε ^ 2 * (u ⬝ᵥ u) := by
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hy,
          dotProduct_comm y u]
        ring
      have h4 : u ⬝ᵥ u = u ⬝ᵥ (colGram F T *ᵥ y) - μ * (u ⬝ᵥ y) := by
        conv_lhs => rw [hu]
        rw [dotProduct_comm, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [h2, h3, hq, ← hμ] at h1
      have h5 : 2 * ε * (u ⬝ᵥ u) = 2 * ε * (u ⬝ᵥ (colGram F T *ᵥ y) - μ * (u ⬝ᵥ y)) := by rw [← h4]
      nlinarith [h1, h5]
    have ha := dot_self_nonneg u
    have hp : 0 ≤ quad F T u - μ * (u ⬝ᵥ u) := sub_nonneg.2 (least_mul_le F T u)
    set a := u ⬝ᵥ u
    set p := quad F T u - μ * a
    have h5 := hP (-a / (p + 1))
    have h6 : 2 * (-a / (p + 1)) * a + (-a / (p + 1)) ^ 2 * p = -(a ^ 2 * (p + 2)) / (p + 1) ^ 2 := by
      field_simp; ring
    rw [h6, le_div_iff₀ (by positivity), zero_mul] at h5
    have h7 : a = 0 := by
      have : a ^ 2 = 0 := le_antisymm (by nlinarith [mul_nonneg (sq_nonneg a) hp]) (sq_nonneg a)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h7)
  · rintro μ ⟨y, hy, h⟩
    have h1 := least_mul_le F T y
    rw [quad_eq, h, dotProduct_smul, smul_eq_mul] at h1
    exact le_of_mul_le_mul_right h1 (dot_self_pos hy)

/-! ### The maximum in `Sig` -/

/-- `parseval k n` as a set of functions of two arguments, with the product topology. -/
def frames (k n : ℕ) : Set (Fin k → Fin n → ℝ) := parseval k n

theorem isCompact_frames (k n : ℕ) : IsCompact (frames k n) := by
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : Fin k => isCompact_univ_pi fun _ : Fin n =>
    isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_ fun F hF i _ j _ => ?_
  · have : frames k n =
        ⋂ i, ⋂ j, {F : Fin k → Fin n → ℝ | ∑ l, F i l * F j l = (1 : Matrix (Fin k) (Fin k) ℝ) i j} := by
      ext F
      simp only [Set.mem_iInter]
      exact Matrix.ext_iff.symm
    rw [this]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ continuous_const
    refine continuous_finsetSum _ fun l _ => ?_
    exact (continuous_apply_apply i l).mul (continuous_apply_apply j l)
  · have h : ∑ l, F i l * F i l = 1 := row_sum hF i
    have h2 := sq_le_dot_self (F i) j
    rw [show F i ⬝ᵥ F i = 1 from h] at h2
    exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h2)

theorem usc_sigma (k n s : ℕ) : UpperSemicontinuous fun F : Fin k → Fin n → ℝ => sigma s F := by
  have h1 : ∀ T : Finset (Fin n), UpperSemicontinuous fun F : Fin k → Fin n → ℝ => leastSq F T := fun T => by
    refine upperSemicontinuous_ciInf (fun F => bddBelow_quad F T) fun y => Continuous.upperSemicontinuous ?_
    refine continuous_finsetSum _ fun j _ => Continuous.pow (continuous_finsetSum _ fun i _ => ?_) 2
    exact continuous_const.mul (continuous_apply_apply i j)
  exact upperSemicontinuous_ciInf (fun F => (Set.finite_range _).bddBelow) fun T => h1 T.1

theorem Sig_attained (hkn : k ≤ n) (s : ℕ) : ∃ F ∈ parseval k n, sigma s F = Sig k n s := by
  obtain ⟨F, hF, hm⟩ := UpperSemicontinuousOn.exists_isMaxOn (s := frames k n) (parseval_ne hkn) (isCompact_frames k n)
    ((usc_sigma k n s).upperSemicontinuousOn _)
  refine ⟨F, hF, le_antisymm ?_ ?_⟩
  · exact le_csSup ⟨sigma s F, by rintro _ ⟨G, hG, rfl⟩; exact hm hG⟩ ⟨F, hF, rfl⟩
  · exact csSup_le ((parseval_ne hkn).image _) (by rintro _ ⟨G, hG, rfl⟩; exact hm hG)

end StripErasureProof
