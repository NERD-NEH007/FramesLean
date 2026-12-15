/-
Section 4, Case E: a pole is empty. Move the heaviest nonpolar site to it; every reading stays
`≥ m`, the total weight stays `2`, and the centroid becomes nonzero, so `det H < 1`.
-/
module

public import Symmetry2n.Sec4Setup

@[expose] public section

namespace Symmetry2n

open Matrix Finset

namespace Sec4Hyp

variable {n : ℕ} {a : Fin n → ℝ} {u : Fin n → V3} {m : ℝ} {ω : ℂ} {τ : Fin n → Fin n}

/-- The pole `(0, 0, ε)`. -/
def poleV (ε : ℝ) : V3 := ![0, 0, ε]

lemma poleV_unit {ε : ℝ} (hε : ε ^ 2 = 1) : UnitV (poleV ε) := by
  rw [unitV_iff]; simp [poleV, hε]

lemma poleV_dot (ε : ℝ) (v : V3) : poleV ε ⬝ᵥ v = ε * v 2 := by
  rw [dot3]; simp [poleV]

/-- **Case E.** If no site sits at the pole `(0,0,ε)`, the configuration is not optimal. -/
theorem caseE (H : Sec4Hyp n a u m ω τ) {ε : ℝ} (hε : ε ^ 2 = 1)
    (hempty : ∀ i, u i 2 ≠ ε) : False := by
  classical
  obtain ⟨j0, hj0, hmax⟩ := H.exists_max_nonpolar
  set A := a j0 with hA
  set w : Fin n → V3 := Function.update u j0 (poleV ε) with hw
  have hwu : ∀ i, UnitV (w i) := by
    intro i
    by_cases h : i = j0
    · subst h; simp [w, poleV_unit hε]
    · simp [w, h, H.hu i]
  -- the reading of the moved site against any other site
  have hmoved : ∀ j, j ≠ j0 → m ≤ rd a w j0 j := by
    intro j hj
    have hwj : w j = u j := by simp [w, hj]
    have hwj0 : w j0 = poleV ε := by simp [w]
    unfold rd; rw [hwj, hwj0, poleV_dot]
    by_cases hnp : Nonpolar (u j)
    · -- neighbour bound and `a j ≤ A`
      have hb := H.neighbor hnp
      have haj := hmax j hnp
      have hz2 : u j 2 ^ 2 ≤ 1 := coord2_sq_le (H.hu j)
      have hεz : ε * u j 2 ≤ 1 := by nlinarith [sq_nonneg (ε - u j 2)]
      have hk := kap_le_quarter
      have hk0 := kap_pos.le
      have hpos : 0 < a j := H.ha j
      have h1 : 1 - u j 2 ^ 2 ≤ 2 * (1 - ε * u j 2) := by nlinarith [sq_nonneg (ε * u j 2 - 1)]
      have h2 : 0 ≤ 1 - u j 2 ^ 2 := by linarith
      calc m ≤ kap * a j ^ 2 * (1 - u j 2 ^ 2) := hb
        _ ≤ (1 / 4) * (a j * A) * (2 * (1 - ε * u j 2)) := by
          have e1 : a j ^ 2 ≤ a j * A := by nlinarith
          have : kap * a j ^ 2 ≤ (1 / 4) * (a j * A) := by nlinarith
          have e3 : 0 ≤ (1 / 4) * (a j * A) := by
            have : 0 < A := H.ha j0
            positivity
          calc kap * a j ^ 2 * (1 - u j 2 ^ 2) ≤ (1 / 4) * (a j * A) * (1 - u j 2 ^ 2) :=
                mul_le_mul_of_nonneg_right this h2
            _ ≤ (1 / 4) * (a j * A) * (2 * (1 - ε * u j 2)) := mul_le_mul_of_nonneg_left h1 e3
        _ = A * a j * (1 - ε * u j 2) / 2 := by ring
    · -- the other pole: the old reading bounds `A a_j`
      rcases not_nonpolar (H.hu j) hnp with hz | hz
      · -- `u j 2 = 1`, so `ε = -1`
        have hne : ε ≠ 1 := fun h => hempty j (by rw [hz, h])
        have hεv : ε = -1 := by
          have : (ε - 1) * (ε + 1) = 0 := by ring_nf; linarith
          rcases mul_eq_zero.1 this with h | h
          · exact absurd (by linarith) hne
          · linarith
        have hold := H.hrd j0 j (Ne.symm hj)
        unfold rd at hold
        have hd := dot_ge_neg_one (H.hu j0) (H.hu j)
        have hA0 : 0 < A := H.ha j0
        have hpos : 0 < a j := H.ha j
        rw [hεv, hz]
        nlinarith [mul_pos hA0 hpos]
      · have hne : ε ≠ -1 := fun h => hempty j (by rw [hz, h])
        have hεv : ε = 1 := by
          have : (ε - 1) * (ε + 1) = 0 := by ring_nf; linarith
          rcases mul_eq_zero.1 this with h | h
          · linarith
          · exact absurd (by linarith) hne
        have hold := H.hrd j0 j (Ne.symm hj)
        unfold rd at hold
        have hd := dot_ge_neg_one (H.hu j0) (H.hu j)
        have hA0 : 0 < A := H.ha j0
        have hpos : 0 < a j := H.ha j
        rw [hεv, hz]
        nlinarith [mul_pos hA0 hpos]
  have hall : ∀ i j, i ≠ j → m ≤ rd a w i j := by
    intro i j hij
    by_cases hi : i = j0
    · subst hi; exact hmoved j (Ne.symm hij)
    · by_cases hj : j = j0
      · subst hj; rw [rd_symm]; exact hmoved i hi
      · have : rd a w i j = rd a u i j := by
          unfold rd; simp [w, hi, hj]
        rw [this]; exact H.hrd i j hij
  have hD := H.hopt a w (fun i => (H.ha i).le) hwu hall
  -- the centroid of the new configuration
  have hcen : ∑ i, a i • w i = A • (poleV ε - u j0) := by
    have : ∑ i, a i • w i = ∑ i, a i • u i + ∑ i, a i • (w i - u i) := by
      rw [← Finset.sum_add_distrib]; congr 1; ext1 i; simp [smul_sub]
    rw [this, H.hcen, zero_add, Finset.sum_eq_single j0]
    · simp [w, hA]
    · intro b _ hb; simp [w, hb]
    · simp
  rw [Dval_eq, H.hsum, hcen] at hD
  have hz : (poleV ε - u j0) 2 ≠ 0 := by
    simp [poleV]; intro h; exact hempty j0 (by linarith)
  have hpos : 0 < (A • (poleV ε - u j0)) ⬝ᵥ (A • (poleV ε - u j0)) := by
    rw [dot3]
    have hA0 : 0 < A := H.ha j0
    have : (A • (poleV ε - u j0)) 2 ≠ 0 := by
      simp only [Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero hA0.ne' hz
    linarith [mul_self_nonneg ((A • (poleV ε - u j0)) 0), mul_self_nonneg ((A • (poleV ε - u j0)) 1),
      mul_self_pos.2 this]
  linarith

end Sec4Hyp

end Symmetry2n
