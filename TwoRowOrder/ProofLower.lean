import TwoRowOrder.ProofAlgebra
import Mathlib.Tactic.Push

/-! The lower bound: antipodal pairs over a square grid, and three points on the equator when `n` is odd. -/
namespace TwoRowOrder.Work
open Matrix

/-- Unit vectors with sum zero whose inner products are at most `1 - 1 / n` give a frame. -/
theorem frame_of_points {ι : Type} [Fintype ι] {n : ℕ} (hn : 2 ≤ n) (hc : Fintype.card ι = n)
    (u : ι → Fin 3 → ℝ) (h1 : ∀ i, u i ⬝ᵥ u i = 1) (h0 : ∑ i, u i = 0)
    (hs : ∀ i j, i ≠ j → u i ⬝ᵥ u j ≤ 1 - 1 / (n : ℝ)) :
    ∃ F ∈ parseval ℂ 2 n, (∀ j, energy (column F j) = 2 / (n : ℝ)) ∧ 2 / (n : ℝ) ^ 3 ≤ least F := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let e : Fin n ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hc])
  choose f hf using fun j : Fin n => bloch_surjective_pf ((2 / (n : ℝ)) • u (e j))
  have hE : ∀ j, energy (f j) = 2 / (n : ℝ) := by
    intro j
    have h := bloch_dot_self_pf (f j)
    rw [hf, smul_dotProduct, dotProduct_smul, h1, smul_eq_mul, smul_eq_mul, mul_one, ← sq] at h
    exact (pow_left_inj₀ (energy_nonneg _) (by positivity) two_ne_zero).1 h.symm
  let F : Matrix (Fin 2) (Fin n) ℂ := fun i j => f j i
  have hcol : ∀ j, column F j = f j := fun j => rfl
  refine ⟨F, (mem_parseval_iff_pf F).2 ⟨?_, ?_⟩, fun j => hE j, ?_⟩
  · simp only [hcol, hE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · simp only [hcol, hf]
    rw [← Finset.smul_sum, Equiv.sum_comp e u, h0, smul_zero]
  · refine le_least hn F _ fun i j hij => ?_
    have := pair_eq (f i) (f j)
    rw [hE, hE, hf, hf, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    change _ ≤ ‖f i 0 * f j 1 - f i 1 * f j 0‖ ^ 2
    rw [this]
    have hs' := hs (e i) (e j) (fun h => hij (e.injective h))
    have : 2 / (n : ℝ) ^ 3 = 2 / (n : ℝ) * (2 / n) * (1 / n) / 2 := by field_simp
    rw [this]
    have hp : 0 ≤ 2 / (n : ℝ) * (2 / n) := by positivity
    nlinarith

/-- A point of the upper patch over `(x, y)`. -/
noncomputable def lift (x y : ℝ) : Fin 3 → ℝ := ![x, y, √(1 - x ^ 2 - y ^ 2)]

theorem lift_facts {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    x ^ 2 ≤ 1 / 4 ∧ y ^ 2 ≤ 1 / 4 ∧ √(1 - x ^ 2 - y ^ 2) ^ 2 = 1 - x ^ 2 - y ^ 2 := by
  have a : x ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
  have b : y ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
  exact ⟨by linarith, by linarith, Real.sq_sqrt (by linarith)⟩

theorem lift_self {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) : lift x y ⬝ᵥ lift x y = 1 := by
  obtain ⟨-, -, h⟩ := lift_facts hx hy
  rw [dot3]; simp only [lift, cons_val]
  linarith

theorem lift_dot_le {x y x' y' : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (hx' : |x'| ≤ 1 / 2) (hy' : |y'| ≤ 1 / 2) :
    lift x y ⬝ᵥ lift x' y' ≤ 1 - ((x - x') ^ 2 + (y - y') ^ 2) / 2 := by
  obtain ⟨-, -, h⟩ := lift_facts hx hy
  obtain ⟨-, -, h'⟩ := lift_facts hx' hy'
  rw [dot3]; simp only [lift, cons_val]
  nlinarith [sq_nonneg (√(1 - x ^ 2 - y ^ 2) - √(1 - x' ^ 2 - y' ^ 2))]

theorem lift_dot_nonneg {x y x' y' : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (hx' : |x'| ≤ 1 / 2)
    (hy' : |y'| ≤ 1 / 2) : 0 ≤ lift x y ⬝ᵥ lift x' y' := by
  obtain ⟨a, b, h⟩ := lift_facts hx hy
  obtain ⟨a', b', h'⟩ := lift_facts hx' hy'
  rw [dot3]; simp only [lift, cons_val]
  have p : √(1 / 2) ≤ √(1 - x ^ 2 - y ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have q : √(1 / 2) ≤ √(1 - x' ^ 2 - y' ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have r : √(1 / 2) * √(1 / 2) = (1 / 2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have s := mul_le_mul p q (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (x + x'), sq_nonneg (y + y')]

theorem lift_dot_equator {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (q : Fin 3 → ℝ) (h1 : q ⬝ᵥ q = 1)
    (h2 : q 2 = 0) : |lift x y ⬝ᵥ q| ≤ 4 / 5 := by
  obtain ⟨a, b, -⟩ := lift_facts hx hy
  rw [dot3, h2] at h1
  rw [dot3, h2]; simp only [lift, cons_val]
  have h1' : q 0 ^ 2 + q 1 ^ 2 = 1 := by linarith
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  have : (x * q 0 + y * q 1) ^ 2 + (x * q 1 - y * q 0) ^ 2 = x ^ 2 + y ^ 2 := by
    linear_combination (x ^ 2 + y ^ 2) * h1'
  rw [mul_zero, add_zero]
  nlinarith [sq_nonneg (x * q 1 - y * q 0)]

/-- `m` points of the square `[-1/2, 1/2]²` with squared distances at least `1 / m`. -/
theorem grid (m : ℕ) : ∃ x y : Fin m → ℝ, (∀ k, |x k| ≤ 1 / 2) ∧ (∀ k, |y k| ≤ 1 / 2) ∧
    ∀ k k', k ≠ k' → 1 / (m : ℝ) ≤ (x k - x k') ^ 2 + (y k - y k') ^ 2 := by
  set r := Nat.sqrt (m - 1) with hr
  have hr1 : r * r ≤ m - 1 := Nat.sqrt_le _
  have hr2 : m - 1 < (r + 1) * (r + 1) := Nat.lt_succ_sqrt (m - 1)
  have coord : ∀ a : ℕ, a ≤ r → |(-1 / 2 + (a : ℝ) / r : ℝ)| ≤ 1 / 2 := by
    intro a ha
    have h0 : 0 ≤ (a : ℝ) / r := by positivity
    have h1 : (a : ℝ) / r ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ha) (by positivity)
    rw [abs_le]; constructor <;> linarith
  refine ⟨fun k => -1 / 2 + ((k.1 % (r + 1) : ℕ) : ℝ) / r, fun k => -1 / 2 + ((k.1 / (r + 1) : ℕ) : ℝ) / r,
    fun k => coord _ (Nat.lt_succ_iff.1 (Nat.mod_lt _ (Nat.succ_pos r))), fun k => coord _ ?_, ?_⟩
  · rw [← Nat.lt_succ_iff]
    exact Nat.div_lt_of_lt_mul (by have := k.2; change k.1 < (r + 1) * (r + 1); omega)
  · intro k k' hk
    have hm : 2 ≤ m := by
      by_contra h
      exact hk (Fin.ext (by have := k.2; have := k'.2; omega))
    have hrpos : 0 < r := Nat.sqrt_pos.2 (by omega)
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hrpos
    have key : 1 / (m : ℝ) ≤ (1 / (r : ℝ)) ^ 2 := by
      rw [div_pow, one_pow]
      apply one_div_le_one_div_of_le (by positivity)
      rw [sq]; exact_mod_cast (by omega : r * r ≤ m)
    have gap : ∀ a b : ℕ, a ≠ b → (1 / (r : ℝ)) ^ 2 ≤ ((-1 / 2 + (a : ℝ) / r) - (-1 / 2 + (b : ℝ) / r)) ^ 2 := by
      intro a b hab
      have : (-1 / 2 + (a : ℝ) / r) - (-1 / 2 + (b : ℝ) / r) = ((a : ℝ) - b) * (1 / r) := by ring
      rw [this, mul_pow]
      have hab' : (1 : ℝ) ≤ ((a : ℝ) - b) ^ 2 := by
        have hz : ((a : ℤ) - b) ≠ 0 := by omega
        have : (1 : ℤ) ≤ ((a : ℤ) - b) ^ 2 := by have := sq_pos_of_ne_zero hz; omega
        exact_mod_cast this
      nlinarith [sq_nonneg (1 / (r : ℝ))]
    have hne : k.1 % (r + 1) ≠ k'.1 % (r + 1) ∨ k.1 / (r + 1) ≠ k'.1 / (r + 1) := by
      by_contra h
      push Not at h
      apply hk
      apply Fin.ext
      rw [← Nat.div_add_mod k.1 (r + 1), ← Nat.div_add_mod k'.1 (r + 1), h.1, h.2]
    rcases hne with h | h
    · have := gap _ _ h
      dsimp only
      nlinarith [sq_nonneg ((-1 / 2 + ((k.1 / (r + 1) : ℕ) : ℝ) / r) - (-1 / 2 + ((k'.1 / (r + 1) : ℕ) : ℝ) / r))]
    · have := gap _ _ h
      dsimp only
      nlinarith [sq_nonneg ((-1 / 2 + ((k.1 % (r + 1) : ℕ) : ℝ) / r) - (-1 / 2 + ((k'.1 % (r + 1) : ℕ) : ℝ) / r))]

/-- `m` antipodal pairs over the grid, together with a given family on the equator. -/
theorem pairs_and_equator {κ : Type} [Fintype κ] {n m : ℕ} (hn : 2 ≤ n) (hc : m + (m + Fintype.card κ) = n)
    (hκ : 1 ≤ m → Fintype.card κ ≠ 0 → 5 ≤ n)
    (q : κ → Fin 3 → ℝ) (h1 : ∀ k, q k ⬝ᵥ q k = 1) (h0 : ∑ k, q k = 0) (h2 : ∀ k, q k 2 = 0)
    (hs : ∀ k l, k ≠ l → q k ⬝ᵥ q l ≤ 1 / 2) :
    ∃ F ∈ parseval ℂ 2 n, (∀ j, energy (column F j) = 2 / (n : ℝ)) ∧ 2 / (n : ℝ) ^ 3 ≤ least F := by
  obtain ⟨x, y, hx, hy, hxy⟩ := grid m
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  let p : Fin m → Fin 3 → ℝ := fun k => lift (x k) (y k)
  have hpp : ∀ k k', k ≠ k' → p k ⬝ᵥ p k' ≤ 1 - 1 / (n : ℝ) := by
    intro k k' hk
    have a := lift_dot_le (hx k) (hy k) (hx k') (hy k')
    have b := hxy k k' hk
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt k.2)
    have c : 1 / (n : ℝ) ≤ 1 / (m : ℝ) / 2 := by
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (by omega : m * 2 ≤ n)
    change lift _ _ ⬝ᵥ lift _ _ ≤ _
    linarith
  have hpn : ∀ k k', 0 ≤ p k ⬝ᵥ p k' := fun k k' => lift_dot_nonneg (hx k) (hy k) (hx k') (hy k')
  have hpq : ∀ k l, |p k ⬝ᵥ q l| ≤ 1 - 1 / (n : ℝ) := by
    intro k l
    have h5 : 5 ≤ n := hκ (Nat.one_le_of_lt k.2) (Fintype.card_pos_iff.2 ⟨l⟩).ne'
    have : 1 / (n : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h5)
    have := lift_dot_equator (hx k) (hy k) (q l) (h1 l) (h2 l)
    change |lift _ _ ⬝ᵥ q l| ≤ _
    linarith
  refine frame_of_points (ι := Fin m ⊕ (Fin m ⊕ κ)) hn (by simpa using hc)
    (Sum.elim p (Sum.elim (fun k => -p k) q)) ?_ ?_ ?_
  · rintro (k | k | l)
    · exact lift_self (hx k) (hy k)
    · simpa using lift_self (hx k) (hy k)
    · exact h1 l
  · simp [Fintype.sum_sum_type, h0]
  · rintro (k | k | l) (k' | k' | l') h <;> simp only [Sum.elim_inl, Sum.elim_inr, neg_dotProduct, dotProduct_neg, neg_neg]
    · exact hpp k k' fun e => h (by rw [e])
    · linarith [hpn k k']
    · exact (abs_le.1 (hpq k l')).2
    · linarith [hpn k k']
    · exact hpp k k' fun e => h (by rw [e])
    · linarith [(abs_le.1 (hpq k l')).1]
    · rw [dotProduct_comm]; exact (abs_le.1 (hpq k' l)).2
    · rw [dotProduct_comm]; linarith [(abs_le.1 (hpq k' l)).1]
    · linarith [hs l l' fun e => h (by rw [e])]

/-- Three equally spaced points of the equator. -/
noncomputable def tri : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![-1 / 2, √3 / 2, 0], ![-1 / 2, -(√3 / 2), 0]]

theorem exists_frame_ge_pf {n : ℕ} (hn : 2 ≤ n) :
    ∃ F ∈ parseval ℂ 2 n, (∀ j, energy (column F j) = 2 / (n : ℝ)) ∧ 2 / (n : ℝ) ^ 3 ≤ least F := by
  rcases Nat.even_or_odd' n with ⟨m, h | h⟩
  · refine pairs_and_equator (κ := Fin 0) (m := m) hn (by simp; omega) (by simp) (fun k => k.elim0) (fun k => k.elim0)
      (by simp) (fun k => k.elim0) (fun k => k.elim0)
  · have s3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
    refine pairs_and_equator (κ := Fin 3) (m := m - 1) hn (by simp; omega) (by intros; omega) tri ?_ ?_ ?_ ?_
    · intro k
      rw [dot3]
      fin_cases k <;> simp [tri] <;> nlinarith
    · ext i
      rw [Finset.sum_apply, Fin.sum_univ_three]
      fin_cases i <;> simp [tri]; norm_num
    · intro k
      fin_cases k <;> simp [tri]
    · intro k l hkl
      rw [dot3]
      fin_cases k <;> fin_cases l <;> first
        | exact absurd rfl hkl
        | (simp [tri]; nlinarith)

end TwoRowOrder.Work
