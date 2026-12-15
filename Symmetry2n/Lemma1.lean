/-
Lemma 1 of the paper: at an optimum the squared norms are constant on the orbits of the full
isometry group of the directions.

The paper argues with strict concavity of the log-score after whitening. We use the same
convexity in multiplicative form: if `σ` is the permutation induced by an isometry `A` and
`b = a ∘ σ`, the geometric mean `c_i = √(a_i b_i)` keeps every reading `≥ m` and has
`det H(c) ≤ (det H(a) + det H(b))/2 = 1`, with equality only when `a_i a_j = b_i b_j` for all
`i ≠ j`; for `n ≥ 3` this forces `a = b`.
-/
module

public import Symmetry2n.Basic

@[expose] public section

namespace Symmetry2n

open Matrix Finset

/-- Orthogonal maps preserve dot products. -/
lemma dot_orth {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ * A = 1) (x y : V3) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hA, one_mulVec]

lemma orth_left_inv {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ * A = 1) (x : V3) :
    Aᵀ *ᵥ (A *ᵥ x) = x := by
  rw [mulVec_mulVec, hA, one_mulVec]

lemma exists_two_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ∃ j k : Fin n, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  by_cases h0 : (i : ℕ) = 0
  · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff, h0], by simp [Fin.ext_iff, h0],
      by simp [Fin.ext_iff]⟩
  · by_cases h1 : (i : ℕ) = 1
    · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff, h1],
        by simp [Fin.ext_iff, h1], by simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]; omega,
        by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]⟩

/-- **Lemma 1.** -/
theorem weights_invariant {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℝ} {u : Fin n → V3} {m : ℝ}
    (hm : 0 < m) (ha : ∀ i, 0 < a i) (hu : ∀ i, UnitV (u i)) (hinj : Function.Injective u)
    (hsum : ∑ i, a i = 2) (hcen : ∑ i, a i • u i = 0)
    (hrd : ∀ i j, i ≠ j → m ≤ rd a u i j) (hopt : IsBlochOptimal n m)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ * A = 1) {σ : Fin n → Fin n}
    (hσ : ∀ i, u (σ i) = A *ᵥ u i) : ∀ i, a (σ i) = a i := by
  -- σ is a permutation
  have hσinj : Function.Injective σ := by
    intro i j h
    apply hinj
    have := congrArg (fun x => Aᵀ *ᵥ x) (show A *ᵥ u i = A *ᵥ u j by rw [← hσ, ← hσ, h])
    simpa [orth_left_inv hA] using this
  let e : Fin n ≃ Fin n := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσinj)
  have he : ∀ i, e i = σ i := fun _ => rfl
  let b : Fin n → ℝ := fun i => a (σ i)
  have hb : ∀ i, 0 < b i := fun i => ha _
  have huσ : ∀ i, u i = Aᵀ *ᵥ u (σ i) := fun i => by rw [hσ, orth_left_inv hA]
  have hdot : ∀ i j, u (σ i) ⬝ᵥ u (σ j) = u i ⬝ᵥ u j := fun i j => by
    rw [hσ, hσ, dot_orth hA]
  -- Dval of a and of b
  have hDa : Dval a u = 1 := by rw [Dval_eq, hsum, hcen]; simp; norm_num
  have hsumb : ∑ i, b i = 2 := by
    rw [← hsum]; exact Equiv.sum_comp e a
  have hcenb : ∑ i, b i • u i = 0 := by
    have : ∑ i, b i • u i = Aᵀ *ᵥ ∑ i, a (σ i) • u (σ i) := by
      rw [mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_smul, ← huσ]
    rw [this, show ∑ i, a (σ i) • u (σ i) = ∑ i, a i • u i from
      Equiv.sum_comp e (fun i => a i • u i), hcen, mulVec_zero]
  have hDb : Dval b u = 1 := by rw [Dval_eq, hsumb, hcenb]; simp; norm_num
  have hrdb : ∀ i j, i ≠ j → m ≤ rd b u i j := by
    intro i j hij
    have := hrd (σ i) (σ j) (hσinj.ne hij)
    unfold rd at this ⊢; rw [hdot] at this; exact this
  -- the geometric mean
  let c : Fin n → ℝ := fun i => √(a i * b i)
  have hc2 : ∀ i, c i ^ 2 = a i * b i := fun i =>
    Real.sq_sqrt (mul_nonneg (ha i).le (hb i).le)
  have hcnn : ∀ i, 0 ≤ c i := fun i => Real.sqrt_nonneg _
  have hd : ∀ i j, 0 ≤ 1 - u i ⬝ᵥ u j := fun i j => by linarith [dot_le_one (hu i) (hu j)]
  have hrdc : ∀ i j, i ≠ j → m ≤ rd c u i j := by
    intro i j hij
    have h1 := hrd i j hij
    have h2 := hrdb i j hij
    have hsq : rd c u i j ^ 2 = rd a u i j * rd b u i j := by
      have : (c i * c j) ^ 2 = (a i * a j) * (b i * b j) := by
        rw [mul_pow, hc2, hc2]; ring
      simp only [rd]
      linear_combination ((1 - u i ⬝ᵥ u j) / 2) ^ 2 * this
    have hnn : 0 ≤ rd c u i j := rd_nonneg hcnn hu i j
    by_contra hlt
    push_neg at hlt
    have hlt2 : rd c u i j ^ 2 < m * m := by nlinarith
    have hmm : m * m ≤ rd a u i j * rd b u i j := mul_le_mul h1 h2 hm.le (le_trans hm.le h1)
    linarith
  have hopt' := hopt c u hcnn hu hrdc
  -- termwise AM-GM
  have hcc : ∀ i j, c i * c j ≤ (a i * a j + b i * b j) / 2 := by
    intro i j
    have h1 : (c i * c j) ^ 2 = (a i * a j) * (b i * b j) := by rw [mul_pow, hc2, hc2]; ring
    have h2 : 0 ≤ c i * c j := mul_nonneg (hcnn i) (hcnn j)
    by_contra hlt
    push_neg at hlt
    have hpq : 0 ≤ (a i * a j + b i * b j) / 2 := by
      have := mul_pos (ha i) (ha j); have := mul_pos (hb i) (hb j); positivity
    have h3 : ((a i * a j + b i * b j) / 2) ^ 2 < (c i * c j) ^ 2 :=
      pow_lt_pow_left₀ hlt hpq two_ne_zero
    nlinarith [sq_nonneg (a i * a j - b i * b j)]
  let T : Fin n → Fin n → ℝ := fun i j =>
    ((a i * a j + b i * b j) / 2 - c i * c j) * (1 - u i ⬝ᵥ u j)
  have hT : ∀ i j, 0 ≤ T i j := fun i j => mul_nonneg (by linarith [hcc i j]) (hd i j)
  have hsumT : ∑ i, ∑ j, T i j = 4 * ((Dval a u + Dval b u) / 2 - Dval c u) := by
    simp only [T, Dval]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hzero : ∑ i, ∑ j, T i j = 0 := by
    have h0 : 0 ≤ ∑ i, ∑ j, T i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hT i j
    rw [hsumT, hDa, hDb] at h0 ⊢
    linarith
  have hTz : ∀ i j, T i j = 0 := by
    intro i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
      fun j _ => hT i j)).1 hzero i (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hT i j)).1 h1 j (Finset.mem_univ _)
  have hprod : ∀ i j, i ≠ j → a i * a j = b i * b j := by
    intro i j hij
    have hdpos : 0 < 1 - u i ⬝ᵥ u j := by
      linarith [dot_lt_one (hu i) (hu j) (hinj.ne hij)]
    have h1 : (a i * a j + b i * b j) / 2 - c i * c j = 0 := by
      have := hTz i j
      simp only [T] at this
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · linarith
    have h2 : (c i * c j) ^ 2 = (a i * a j) * (b i * b j) := by rw [mul_pow, hc2, hc2]; ring
    have hx : c i * c j = (a i * a j + b i * b j) / 2 := by linarith
    have h3 : (a i * a j - b i * b j) ^ 2 = 0 := by
      linear_combination (-4 * (c i * c j + (a i * a j + b i * b j) / 2)) * hx + 4 * h2
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  intro i
  obtain ⟨j, k, hji, hki, hjk⟩ := exists_two_ne hn i
  have e1 := hprod i j (Ne.symm hji)
  have e2 := hprod i k (Ne.symm hki)
  have e3 := hprod j k hjk
  have hpos : 0 < a j * a k := mul_pos (ha j) (ha k)
  have hsq : a i ^ 2 = b i ^ 2 := by
    have : a i ^ 2 * (a j * a k) = b i ^ 2 * (a j * a k) := by
      calc a i ^ 2 * (a j * a k) = (a i * a j) * (a i * a k) := by ring
        _ = (b i * b j) * (b i * b k) := by rw [e1, e2]
        _ = b i ^ 2 * (b j * b k) := by ring
        _ = b i ^ 2 * (a j * a k) := by rw [e3]
    exact mul_right_cancel₀ hpos.ne' this
  have := ha i; have := hb i
  show b i = a i
  nlinarith [sq_nonneg (a i - b i), sq_nonneg (a i + b i)]

end Symmetry2n
