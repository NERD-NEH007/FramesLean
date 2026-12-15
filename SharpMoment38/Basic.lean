module

public import SharpMoment38.Imports
public import SharpMoment38.Statement

/-!
# Basic objects: determinants of column triples and the fourth determinant moment
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset

/-- Determinant of the `3 × 3` matrix with columns `a`, `b`, `c`. -/
def detv (a b c : Fin 3 → ℂ) : ℂ :=
  a 0 * (b 1 * c 2 - c 1 * b 2) - b 0 * (a 1 * c 2 - c 1 * a 2) + c 0 * (a 1 * b 2 - b 1 * a 2)

/-- `|det(a, b, c)|²`. -/
noncomputable def dd (a b c : Fin 3 → ℂ) : ℝ := Complex.normSq (detv a b c)

/-- The fourth determinant moment over ordered triples: `∑_{i,j,k} |det(xᵢ, xⱼ, xₖ)|⁴`. -/
noncomputable def D4 {n : ℕ} (x : Fin n → Fin 3 → ℂ) : ℝ :=
  ∑ i, ∑ j, ∑ k, dd (x i) (x j) (x k) ^ 2

/-- Columns of a `3 × n` matrix. -/
def cols {n : ℕ} (Φ : Matrix (Fin 3) (Fin n) ℂ) : Fin n → Fin 3 → ℂ := fun j r => Φ r j

lemma detv_swap12 (a b c : Fin 3 → ℂ) : detv b a c = - detv a b c := by unfold detv; ring
lemma detv_swap23 (a b c : Fin 3 → ℂ) : detv a c b = - detv a b c := by unfold detv; ring
lemma detv_self12 (a c : Fin 3 → ℂ) : detv a a c = 0 := by unfold detv; ring
lemma detv_self23 (a b : Fin 3 → ℂ) : detv a b b = 0 := by unfold detv; ring
lemma detv_self13 (a b : Fin 3 → ℂ) : detv a b a = 0 := by unfold detv; ring

lemma dd_swap12 (a b c : Fin 3 → ℂ) : dd b a c = dd a b c := by
  rw [dd, dd, detv_swap12, Complex.normSq_neg]
lemma dd_swap23 (a b c : Fin 3 → ℂ) : dd a c b = dd a b c := by
  rw [dd, dd, detv_swap23, Complex.normSq_neg]
lemma dd_self12 (a c : Fin 3 → ℂ) : dd a a c = 0 := by simp [dd, detv_self12]
lemma dd_self23 (a b : Fin 3 → ℂ) : dd a b b = 0 := by simp [dd, detv_self23]
lemma dd_self13 (a b : Fin 3 → ℂ) : dd a b a = 0 := by simp [dd, detv_self13]
lemma dd_nonneg (a b c : Fin 3 → ℂ) : 0 ≤ dd a b c := Complex.normSq_nonneg _

lemma detv_mulVec (A : Matrix (Fin 3) (Fin 3) ℂ) (a b c : Fin 3 → ℂ) :
    detv (A *ᵥ a) (A *ᵥ b) (A *ᵥ c) = A.det * detv a b c := by
  simp only [detv, Matrix.det_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma dd_mulVec (A : Matrix (Fin 3) (Fin 3) ℂ) (a b c : Fin 3 → ℂ) :
    dd (A *ᵥ a) (A *ᵥ b) (A *ᵥ c) = Complex.normSq A.det * dd a b c := by
  simp [dd, detv_mulVec, Complex.normSq_mul]

lemma D4_mulVec {n : ℕ} (A : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin n → Fin 3 → ℂ) :
    D4 (fun i => A *ᵥ x i) = Complex.normSq A.det ^ 2 * D4 x := by
  simp only [D4, dd_mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

lemma D4_nonneg {n : ℕ} (x : Fin n → Fin 3 → ℂ) : 0 ≤ D4 x := by
  unfold D4; positivity

/-- A symmetric function of three indices that vanishes when two indices agree sums to six
times its sum over strictly increasing triples. -/
lemma sum_three_eq_six_mul {n : ℕ} (f : Fin n → Fin n → Fin n → ℝ)
    (h12 : ∀ i j k, f j i k = f i j k) (h23 : ∀ i j k, f i k j = f i j k)
    (hz12 : ∀ i k, f i i k = 0) (hz23 : ∀ i j, f i j j = 0) :
    ∑ i, ∑ j, ∑ k, f i j k =
      6 * ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then f i j k else 0 := by
  have hz13 : ∀ i j, f i j i = 0 := fun i j => by rw [h23]; exact hz12 i j
  set g : Fin n → Fin n → Fin n → ℝ := fun i j k => if i < j ∧ j < k then f i j k else 0 with hg
  have key : ∀ i j k, f i j k = g i j k + g i k j + g j i k + g j k i + g k i j + g k j i := by
    intro i j k
    have p1 := h12 i j k; have p2 := h23 i j k; have p3 := h12 i k j
    have p4 := h23 j i k; have p5 := h12 j k i
    simp only [hg]
    by_cases eij : i = j
    · subst eij; simp [hz12, hz13]
    by_cases ejk : j = k
    · subst ejk; simp [hz13, hz23]
    by_cases eik : i = k
    · subst eik; simp [hz13]
    split_ifs <;> first | (exfalso; omega) | linarith
  have s1 : ∑ i, ∑ j, ∑ k, g i k j = ∑ i, ∑ j, ∑ k, g i j k :=
    Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have s2 : ∑ i, ∑ j, ∑ k, g j i k = ∑ i, ∑ j, ∑ k, g i j k := Finset.sum_comm
  have s3 : ∑ i, ∑ j, ∑ k, g j k i = ∑ i, ∑ j, ∑ k, g i j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have s4 : ∑ i, ∑ j, ∑ k, g k i j = ∑ i, ∑ j, ∑ k, g i j k := by
    rw [← s3]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have s5 : ∑ i, ∑ j, ∑ k, g k j i = ∑ i, ∑ j, ∑ k, g i j k := by
    rw [← s3]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  calc ∑ i, ∑ j, ∑ k, f i j k
      = ∑ i, ∑ j, ∑ k, (g i j k + g i k j + g j i k + g j k i + g k i j + g k j i) := by
        simp_rw [← key]
    _ = 6 * ∑ i, ∑ j, ∑ k, g i j k := by
        simp only [Finset.sum_add_distrib, s1, s2, s3, s4, s5]; ring

end SharpMoment38
