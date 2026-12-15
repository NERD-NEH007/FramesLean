/-
From a maximizer to Bloch data: `M_n > 0`, all readings `≥ M_n`, distinct lines,
positive norms, `Σ a = 2`, `Σ a u = 0`, and the improvement test of §2
("A test for improvement") in the form `IsBlochOptimal n M_n`.
-/
module

public import Symmetry2n.Whiten
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

namespace Symmetry2n

open Matrix Finset Complex

variable {n : ℕ}

/-- Squared norms of the columns. -/
noncomputable def fw (F : Matrix (Fin 2) (Fin n) ℂ) (i : Fin n) : ℝ := wt (fun r => F r i)

/-- Bloch directions of the columns. -/
noncomputable def fu (F : Matrix (Fin 2) (Fin n) ℂ) (i : Fin n) : V3 := blochVec (fun r => F r i)

lemma minor2_swap (F : Matrix (Fin 2) (Fin n) ℂ) (i j : Fin n) :
    normSq (minor2 F j i) = normSq (minor2 F i j) := by
  rw [show minor2 F j i = -minor2 F i j by unfold minor2; ring, Complex.normSq_neg]

lemma bddBelow_minors (F : Matrix (Fin 2) (Fin n) ℂ) :
    BddBelow (Set.range fun p : {p : Fin n × Fin n // p.1 < p.2} =>
      normSq (minor2 F p.1.1 p.1.2)) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact normSq_nonneg _⟩

lemma minMinorSq_le (F : Matrix (Fin 2) (Fin n) ℂ) {i j : Fin n} (hij : i ≠ j) :
    minMinorSq F ≤ normSq (minor2 F i j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact ciInf_le (bddBelow_minors F) ⟨(i, j), h⟩
  · rw [← minor2_swap]; exact ciInf_le (bddBelow_minors F) ⟨(j, i), h⟩

lemma pairs_nonempty (hn : 2 ≤ n) : Nonempty {p : Fin n × Fin n // p.1 < p.2} :=
  ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩⟩

/-- The minimum is attained. -/
lemma exists_minMinorSq_eq (hn : 2 ≤ n) (F : Matrix (Fin 2) (Fin n) ℂ) :
    ∃ i j : Fin n, i ≠ j ∧ minMinorSq F = normSq (minor2 F i j) := by
  haveI := pairs_nonempty hn
  obtain ⟨p, hp⟩ := exists_eq_ciInf_of_finite
    (f := fun p : {p : Fin n × Fin n // p.1 < p.2} => normSq (minor2 F p.1.1 p.1.2))
  exact ⟨p.1.1, p.1.2, p.2.ne, hp.symm⟩

lemma rd_fw_fu (F : Matrix (Fin 2) (Fin n) ℂ) (i j : Fin n) :
    rd (fw F) (fu F) i j = normSq (minor2 F i j) :=
  rd_wt_blochVec F i j

/-- `M_n > 0` for `n ≥ 2`: some Parseval frame has positive minimal minor. -/
lemma exists_pos_frame (hn : 2 ≤ n) :
    ∃ F : Matrix (Fin 2) (Fin n) ℂ, IsParseval F ∧ 0 < minMinorSq F := by
  let z : Fin n → ℝ := fun i => (i : ℝ) / n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hz0 : ∀ i, 0 ≤ z i := fun i => by positivity
  have hz1 : ∀ i, z i < 1 := fun i => by
    show (i : ℝ) / n < 1
    rw [div_lt_one hnpos]; exact_mod_cast i.isLt
  let w : Fin n → V3 := fun i => ![√(1 - z i ^ 2), 0, z i]
  have hw : ∀ i, UnitV (w i) := by
    intro i; rw [unitV_iff]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [Real.sq_sqrt (by nlinarith [hz0 i, hz1 i])]; ring
  have hwinj : ∀ i j, i ≠ j → w i ≠ w j := by
    intro i j hij h
    have h2 := congrFun h 2
    simp only [w, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
    apply hij; apply Fin.ext
    have : (i : ℝ) = j := by
      have := h2; simp only [z] at this; field_simp at this; exact this
    exact_mod_cast this
  let c : Fin n → ℝ := fun _ => 1
  have hrdpos : ∀ i j, i ≠ j → 0 < rd c w i j := by
    intro i j hij
    unfold rd
    have := dot_lt_one (hw i) (hw j) (hwinj i j hij)
    simp only [c]; linarith
  have hD : 0 < Dval c w :=
    Dval_pos (fun _ => zero_le_one) hw (hrdpos ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]))
  obtain ⟨F, hF, hmin⟩ := exists_parseval_of_config c w (fun _ => zero_le_one) hw hD
  refine ⟨F, hF, ?_⟩
  obtain ⟨i, j, hij, hij'⟩ := exists_minMinorSq_eq hn F
  rw [hij', hmin]
  exact div_pos (hrdpos i j hij) hD

lemma minMinorSq_pos_of_maximizer (hn : 2 ≤ n) {F : Matrix (Fin 2) (Fin n) ℂ}
    (hF : IsMaximizer F) : 0 < minMinorSq F := by
  obtain ⟨F', hF', hpos⟩ := exists_pos_frame hn
  exact lt_of_lt_of_le hpos (hF.2 F' hF')

/-- **Improvement test (§2).** A maximizer's minimum `m` is Bloch-optimal: no configuration
with all readings `≥ m` has `det H < 1`. -/
theorem blochOptimal_of_maximizer (hn : 2 ≤ n) {F : Matrix (Fin 2) (Fin n) ℂ}
    (hF : IsMaximizer F) : IsBlochOptimal n (minMinorSq F) := by
  intro c w hc hw hrd
  by_contra hlt
  push_neg at hlt
  have hm := minMinorSq_pos_of_maximizer hn hF
  set m := minMinorSq F
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hD : 0 < Dval c w := Dval_pos hc hw (lt_of_lt_of_le hm (hrd _ _ h01))
  obtain ⟨F', hF', hmin⟩ := exists_parseval_of_config c w hc hw hD
  obtain ⟨i, j, hij, hij'⟩ := exists_minMinorSq_eq hn F'
  have : m < minMinorSq F' := by
    rw [hij', hmin, lt_div_iff₀ hD]
    have := hrd i j hij
    nlinarith
  exact absurd (hF.2 F' hF') (not_le.2 this)

/-- Bloch data of a maximizer. -/
structure MaxData (n : ℕ) (F : Matrix (Fin 2) (Fin n) ℂ) : Prop where
  hm : 0 < minMinorSq F
  ha : ∀ i, 0 < fw F i
  hu : ∀ i, UnitV (fu F i)
  hinj : Function.Injective (fu F)
  hrd : ∀ i j, i ≠ j → minMinorSq F ≤ rd (fw F) (fu F) i j
  hsum : ∑ i, fw F i = 2
  hcen : ∑ i, fw F i • fu F i = 0
  hopt : IsBlochOptimal n (minMinorSq F)
  hcol : ∀ i, (fun r => F r i) ≠ 0

theorem maxData_of_maximizer (hn : 2 ≤ n) {F : Matrix (Fin 2) (Fin n) ℂ}
    (hF : IsMaximizer F) : MaxData n F := by
  have hm := minMinorSq_pos_of_maximizer hn hF
  have hrd : ∀ i j, i ≠ j → minMinorSq F ≤ rd (fw F) (fu F) i j := fun i j hij => by
    rw [rd_fw_fu]; exact minMinorSq_le F hij
  have hpos : ∀ i j, i ≠ j → 0 < rd (fw F) (fu F) i j := fun i j hij =>
    lt_of_lt_of_le hm (hrd i j hij)
  have hother : ∀ i : Fin n, ∃ j, j ≠ i := by
    intro i
    by_cases h : (i : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff, h]⟩
    · exact ⟨⟨0, by omega⟩, by simp [Fin.ext_iff]; omega⟩
  have ha : ∀ i, 0 < fw F i := by
    intro i
    obtain ⟨j, hj⟩ := hother i
    have h := hpos i j (Ne.symm hj)
    rcases (wt_nonneg (fun r => F r i)).lt_or_eq with h' | h'
    · exact h'
    · exfalso; unfold rd at h; rw [show fw F i = 0 from h'.symm] at h; simp at h
  have hcol : ∀ i, (fun r => F r i) ≠ 0 := fun i h => by
    have := ha i; unfold fw at this; rw [h] at this; simp [wt] at this
  have hu : ∀ i, UnitV (fu F i) := fun i => blochVec_unit (hcol i)
  refine ⟨hm, ha, hu, ?_, hrd, ?_, ?_, blochOptimal_of_maximizer hn hF, hcol⟩
  · intro i j h
    by_contra hij
    have := hpos i j hij
    unfold rd at this; rw [h, show fu F j ⬝ᵥ fu F j = 1 from hu j] at this; simp at this
  · exact sum_wt_of_parseval hF.1
  · rw [← sum_bvec_of_parseval hF.1]
    exact Finset.sum_congr rfl fun i _ => wt_smul_blochVec _

lemma blochSet_eq_range {F : Matrix (Fin 2) (Fin n) ℂ} (hcol : ∀ i, (fun r => F r i) ≠ 0) :
    blochSet F = Set.range (fu F) := by
  ext x; constructor
  · rintro ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, hcol i, rfl⟩

end Symmetry2n
