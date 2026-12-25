import TwoRowOrder.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Columns as vectors in space: the identities, the pair form of the minors, the average bound, the tetrahedron. -/
namespace TwoRowOrder.Work
open Matrix

variable {n : ℕ}

theorem dot3 (x y : Fin 3 → ℝ) : x ⬝ᵥ y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [dotProduct, Fin.sum_univ_three]

theorem bloch_zero (f : Fin 2 → ℂ) : bloch f 0 = 2 * ((f 0).re * (f 1).re + (f 0).im * (f 1).im) := by
  simp [bloch]

theorem bloch_one (f : Fin 2 → ℂ) : bloch f 1 = 2 * ((f 0).im * (f 1).re - (f 0).re * (f 1).im) := by
  simp [bloch]; ring

theorem bloch_two (f : Fin 2 → ℂ) : bloch f 2 = Complex.normSq (f 0) - Complex.normSq (f 1) := by
  simp [bloch]

theorem bloch_dot_self_pf (f : Fin 2 → ℂ) : bloch f ⬝ᵥ bloch f = energy f ^ 2 := by
  rw [dot3, bloch_zero, bloch_one, bloch_two, energy]
  simp only [Complex.normSq_apply]
  ring

theorem pair_eq (f g : Fin 2 → ℂ) :
    ‖f 0 * g 1 - f 1 * g 0‖ ^ 2 = (energy f * energy g - bloch f ⬝ᵥ bloch g) / 2 := by
  rw [← Complex.normSq_eq_norm_sq, dot3, bloch_zero, bloch_one, bloch_two, bloch_zero, bloch_one, bloch_two, energy,
    energy]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

theorem energy_nonneg (f : Fin 2 → ℂ) : 0 ≤ energy f :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem minor_pair (F : Matrix (Fin 2) (Fin n) ℂ) (c : Fin 2 ↪o Fin n) :
    minor F c = ‖F 0 (c 0) * F 1 (c 1) - F 1 (c 0) * F 0 (c 1)‖ ^ 2 := by
  rw [minor, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, id]
  congr 2
  ring

theorem minor_eq_pf (F : Matrix (Fin 2) (Fin n) ℂ) (c : Fin 2 ↪o Fin n) :
    minor F c = (energy (column F (c 0)) * energy (column F (c 1)) -
      bloch (column F (c 0)) ⬝ᵥ bloch (column F (c 1))) / 2 := by
  rw [minor_pair, ← pair_eq]
  rfl

theorem bloch_surjective_pf : Function.Surjective bloch := by
  intro x
  set a := √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hge : 0 ≤ a + x 2 := by
    have : |x 2| ≤ a := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]) ha0
    linarith [neg_abs_le (x 2)]
  rcases hge.eq_or_lt with h | h
  · have h2 : x 2 = -a := by linarith
    have h0 : x 0 = 0 := by
      have : x 0 ^ 2 + x 1 ^ 2 = 0 := by rw [h2] at ha2; linarith
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by
      have : x 0 ^ 2 + x 1 ^ 2 = 0 := by rw [h2] at ha2; linarith
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    refine ⟨![0, Complex.mk (√a) 0], ?_⟩
    ext i
    fin_cases i
    · change bloch _ 0 = x 0
      rw [bloch_zero, h0]; simp
    · change bloch _ 1 = x 1
      rw [bloch_one, h1]; simp
    · change bloch _ 2 = x 2
      rw [bloch_two, h2]; simp [Complex.normSq_apply, Real.mul_self_sqrt ha0]
  · set p := √((a + x 2) / 2) with hp
    have hp0 : 0 < p := Real.sqrt_pos.2 (by linarith)
    have hp2 : p ^ 2 = (a + x 2) / 2 := Real.sq_sqrt (by linarith)
    refine ⟨![Complex.mk p 0, Complex.mk (x 0 / (2 * p)) (-(x 1) / (2 * p))], ?_⟩
    ext i
    fin_cases i
    · change bloch _ 0 = x 0
      rw [bloch_zero]; simp; field_simp
    · change bloch _ 1 = x 1
      rw [bloch_one]; simp; field_simp
    · change bloch _ 2 = x 2
      rw [bloch_two]
      simp only [Complex.normSq_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      have e : x 0 ^ 2 + x 1 ^ 2 = (a - x 2) * (2 * p ^ 2) := by rw [hp2]; linarith
      have e4 : p ^ 2 * p ^ 2 = p ^ 2 * ((a + x 2) / 2) := by rw [← hp2]
      nlinarith

theorem mem_parseval_iff_pf (F : Matrix (Fin 2) (Fin n) ℂ) :
    F ∈ parseval ℂ 2 n ↔ ∑ j, energy (column F j) = 2 ∧ ∑ j, bloch (column F j) = 0 := by
  have h00 : (F * Fᴴ) 0 0 = ((∑ j, Complex.normSq (F 0 j) : ℝ) : ℂ) := by
    simp [Matrix.mul_apply, Complex.mul_conj]
  have h11 : (F * Fᴴ) 1 1 = ((∑ j, Complex.normSq (F 1 j) : ℝ) : ℂ) := by
    simp [Matrix.mul_apply, Complex.mul_conj]
  have h01 : (F * Fᴴ) 0 1 = ∑ j, F 0 j * star (F 1 j) := by simp [Matrix.mul_apply]
  have h10 : (F * Fᴴ) 1 0 = star (∑ j, F 0 j * star (F 1 j)) := by
    simp [Matrix.mul_apply, mul_comm]
  have e : ∑ j, energy (column F j) = ∑ j, Complex.normSq (F 0 j) + ∑ j, Complex.normSq (F 1 j) := by
    rw [← Finset.sum_add_distrib]; rfl
  have b0 : (∑ j, bloch (column F j)) 0 = 2 * (∑ j, F 0 j * star (F 1 j)).re := by
    rw [Finset.sum_apply, Complex.re_sum, Finset.mul_sum]; rfl
  have b1 : (∑ j, bloch (column F j)) 1 = 2 * (∑ j, F 0 j * star (F 1 j)).im := by
    rw [Finset.sum_apply, Complex.im_sum, Finset.mul_sum]; rfl
  have b2 : (∑ j, bloch (column F j)) 2 = ∑ j, Complex.normSq (F 0 j) - ∑ j, Complex.normSq (F 1 j) := by
    rw [Finset.sum_apply, ← Finset.sum_sub_distrib]; rfl
  have key : F ∈ parseval ℂ 2 n ↔ ∑ j, Complex.normSq (F 0 j) = 1 ∧ ∑ j, Complex.normSq (F 1 j) = 1 ∧
      ∑ j, F 0 j * star (F 1 j) = 0 := by
    change F * Fᴴ = 1 ↔ _
    rw [← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, h00, h11, h01, h10]
    constructor
    · rintro ⟨⟨p, q⟩, -, s⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa using congrArg Complex.re p
      · simpa using congrArg Complex.re s
      · simpa using q
    · rintro ⟨p, q, s⟩
      rw [p, q, s]; simp
  rw [key, e]
  constructor
  · rintro ⟨p, q, s⟩
    refine ⟨by rw [p, q]; norm_num, ?_⟩
    ext i
    fin_cases i
    · exact b0.trans (by rw [s]; simp)
    · exact b1.trans (by rw [s]; simp)
    · exact b2.trans (by rw [p, q]; simp)
  · rintro ⟨p, q⟩
    rw [q] at b0 b1 b2
    simp only [Pi.zero_apply] at b0 b1 b2
    refine ⟨by linarith, by linarith, Complex.ext ?_ ?_⟩
    · simpa using b0.symm
    · simpa using b1.symm

theorem sum_dot (x : Fin 3 → ℝ) (z : Fin n → Fin 3 → ℝ) : ∑ j, x ⬝ᵥ z j = x ⬝ᵥ ∑ j, z j := by
  simp only [dot3, Finset.sum_apply, Finset.sum_add_distrib, Finset.mul_sum]

theorem sum_minors_through_pf (F : Matrix (Fin 2) (Fin n) ℂ) (hF : F ∈ parseval ℂ 2 n) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, ‖F 0 i * F 1 j - F 1 i * F 0 j‖ ^ 2 = energy (column F i) := by
  obtain ⟨h1, h2⟩ := (mem_parseval_iff_pf F).1 hF
  have h0 : ‖F 0 i * F 1 i - F 1 i * F 0 i‖ ^ 2 = 0 := by rw [mul_comm (F 0 i), sub_self]; simp
  rw [Finset.sum_erase (f := fun j => ‖F 0 i * F 1 j - F 1 i * F 0 j‖ ^ 2) _ h0]
  have : ∀ j, ‖F 0 i * F 1 j - F 1 i * F 0 j‖ ^ 2 =
      (energy (column F i) * energy (column F j) - bloch (column F i) ⬝ᵥ bloch (column F j)) / 2 :=
    fun j => pair_eq (column F i) (column F j)
  simp_rw [this, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_dot, h1, h2]
  simp

/-- The least squared minor is at most the squared minor of any two different columns. -/
theorem least_le_pair (F : Matrix (Fin 2) (Fin n) ℂ) {i j : Fin n} (h : i ≠ j) :
    least F ≤ ‖F 0 i * F 1 j - F 1 i * F 0 j‖ ^ 2 := by
  have key : ∀ i j : Fin n, i < j → least F ≤ ‖F 0 i * F 1 j - F 1 i * F 0 j‖ ^ 2 := by
    intro i j hij
    have hm : StrictMono ![i, j] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    have := ciInf_le (Set.finite_range (minor F)).bddBelow (OrderEmbedding.ofStrictMono _ hm)
    rw [minor_pair] at this
    exact this
  rcases lt_or_gt_of_ne h with h | h
  · exact key i j h
  · have := key j i h
    rwa [← norm_neg, show -(F 0 j * F 1 i - F 1 j * F 0 i) = F 0 i * F 1 j - F 1 i * F 0 j by ring] at this

theorem nonempty_emb (hn : 2 ≤ n) : Nonempty (Fin 2 ↪o Fin n) := ⟨Fin.castLEOrderEmb hn⟩

theorem emb_ne (c : Fin 2 ↪o Fin n) : c 0 ≠ c 1 := fun h => by simpa using c.injective h

theorem le_least (hn : 2 ≤ n) (F : Matrix (Fin 2) (Fin n) ℂ) (a : ℝ)
    (h : ∀ i j, i ≠ j → a ≤ ‖F 0 i * F 1 j - F 1 i * F 0 j‖ ^ 2) : a ≤ least F := by
  have := nonempty_emb hn
  exact le_ciInf fun c => by rw [minor_pair]; exact h _ _ (emb_ne c)

theorem least_of_lt (hn : n < 2) (F : Matrix (Fin 2) (Fin n) ℂ) : least F = 0 := by
  have : IsEmpty (Fin 2 ↪o Fin n) := ⟨fun c => by
    have := Fintype.card_le_of_injective c c.injective
    simp at this; omega⟩
  exact Real.iInf_of_isEmpty _

theorem energy_ge (F : Matrix (Fin 2) (Fin n) ℂ) (hF : F ∈ parseval ℂ 2 n) (i : Fin n) :
    ((n : ℝ) - 1) * least F ≤ energy (column F i) := by
  rw [← sum_minors_through_pf F hF i]
  have := Finset.card_nsmul_le_sum (Finset.univ.erase i) (fun j => ‖F 0 i * F 1 j - F 1 i * F 0 j‖ ^ 2) (least F)
    (fun j hj => least_le_pair F (Finset.ne_of_mem_erase hj).symm)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (Nat.one_le_of_lt i.2), Nat.cast_one] at this
  exact this

theorem least_le_average_pf (F : Matrix (Fin 2) (Fin n) ℂ) (hF : F ∈ parseval ℂ 2 n) :
    least F ≤ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rcases lt_or_ge n 2 with hn | hn
  · rw [least_of_lt hn]
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    all_goals simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [le_div_iff₀ (by nlinarith)]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => energy_ge F hF i
    rw [((mem_parseval_iff_pf F).1 hF).1] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith

theorem M_two_minor (F : Matrix (Fin 2) (Fin 2) ℂ) (hF : F ∈ parseval ℂ 2 2) : least F = 1 := by
  have h0 := sum_minors_through_pf F hF 0
  have h1 := sum_minors_through_pf F hF 1
  have h2 := ((mem_parseval_iff_pf F).1 hF).1
  rw [Fin.sum_univ_two] at h2
  rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton] at h0
  rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton,
    ← norm_neg, show -(F 0 1 * F 1 0 - F 1 1 * F 0 0) = F 0 0 * F 1 1 - F 1 0 * F 0 1 by ring] at h1
  have h : ‖F 0 0 * F 1 1 - F 1 0 * F 0 1‖ ^ 2 = 1 := by linarith
  apply le_antisymm
  · rw [← h]; exact least_le_pair F (by decide)
  · refine le_least le_rfl F 1 ?_
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h.ge
    · refine h.ge.trans (le_of_eq ?_)
      rw [← norm_neg]; congr 2; change _ = F 0 1 * F 1 0 - F 1 1 * F 0 0; ring
    · exact absurd rfl hij

theorem tetra_pair (i j : Fin 4) (h : i ≠ j) :
    ‖tetraFrame 0 i * tetraFrame 1 j - tetraFrame 1 i * tetraFrame 0 j‖ ^ 2 = 1 / 6 := by
  have s2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have s3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have s6 : √6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [← Complex.normSq_eq_norm_sq]
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h
    | (simp [tetraFrame, Complex.normSq_apply]
       ring_nf
       simp only [s2, s3, s6]
       norm_num)

theorem tetraFrame_spec_pf :
    tetraFrame ∈ parseval ℂ 2 4 ∧ ∀ c : Fin 2 ↪o Fin 4, minor tetraFrame c = 1 / 6 := by
  have s2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have s3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have s6 : √6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  refine ⟨(mem_parseval_iff_pf _).2 ⟨?_, ?_⟩, fun c => by rw [minor_pair]; exact tetra_pair _ _ (emb_ne c)⟩
  · simp [Fin.sum_univ_four, energy, column, tetraFrame, Complex.normSq_apply]
    ring_nf
    simp only [s2, s3, s6]
    norm_num
  · ext i
    rw [Finset.sum_apply, Fin.sum_univ_four]
    fin_cases i
    · change bloch _ 0 + bloch _ 0 + bloch _ 0 + bloch _ 0 = 0
      simp only [bloch_zero]
      simp [column, tetraFrame]
      ring
    · change bloch _ 1 + bloch _ 1 + bloch _ 1 + bloch _ 1 = 0
      simp only [bloch_one]
      simp [column, tetraFrame]
      try ring
    · change bloch _ 2 + bloch _ 2 + bloch _ 2 + bloch _ 2 = 0
      simp only [bloch_two]
      simp [column, tetraFrame, Complex.normSq_apply]
      ring_nf
      simp only [s2, s3, s6]
      norm_num

end TwoRowOrder.Work
