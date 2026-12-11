module
public import FramesCeiling.Normalization
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Removing a column and normalizing its row Gram matrix transfers the weighted floor bound. -/
public section
namespace CeilingProof
open Matrix

noncomputable def energy {d n} (F : Mat d n) (k : Fin n) : ℝ := ∑ i, Complex.normSq (F i k)

theorem energy_sum {d n} (F : Mat d n) (hF : F * Fᴴ = 1) : ∑ k, energy F k = d := by
  unfold energy
  rw [Finset.sum_comm]
  have row (i : Fin d) : ∑ j, Complex.normSq (F i j) = 1 := by
    have h := congrArg (fun A : Mat d d => (A i i).re) hF
    simpa [Matrix.mul_apply, Complex.star_def, Complex.mul_conj, Complex.re_sum] using h
  simp [row]

theorem large_column {d n} (F : Mat d (n+1)) (hF : F * Fᴴ = 1) :
    ∃ k, (d : ℝ) / (n+1) ≤ energy F k := by
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  obtain ⟨k,_,hk⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) Finset.univ_nonempty
    (f := fun _ : Fin (n+1) => (d : ℝ)/(n+1)) (g := energy F) (by
      rw [energy_sum F hF]
      simp [nsmul_eq_mul, mul_div_cancel₀, hn])
  exact ⟨k,hk⟩

theorem deletion_mass {d n} (F : Mat d (n+1)) (hF : F * Fᴴ = 1) (k : Fin (n+1)) :
    mass (F.submatrix id k.succAbove) = 1 - energy F k := by
  let V : Mat d 1 := fun i _ => F i k
  let D := F.submatrix id k.succAbove
  have hf : D * Dᴴ = 1 - V * Vᴴ := by
    ext i j
    have h := congrArg (fun A : Mat d d => A i j) hF
    change (∑ b, F i b * star (F j b)) = (1 : Mat d d) i j at h
    rw [Fin.sum_univ_succAbove _ k] at h
    change (∑ b, F i (k.succAbove b) * star (F j (k.succAbove b))) =
      (1 : Mat d d) i j - (V * Vᴴ) i j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    exact eq_sub_of_add_eq' h
  change mass D = _
  rw [mass_eq_sum]
  calc _ = (D * Dᴴ).det.re := congrArg Complex.re (RectangularCB.sum_normSq D)
       _ = _ := ?_
  rw [hf, Matrix.det_one_sub_mul_comm, Matrix.det_fin_one]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re, sub_right_inj]
  change (∑ i, star (F i k) * F i k).re = _
  simp only [energy, Complex.re_sum, Complex.star_def]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]


theorem deletion {d n} (hd : d ≤ n) (H : AtRank d n) : AtRank d (n+1) := by
  intro F hF t ht
  by_cases hp : 0 < t
  · obtain ⟨k,hk⟩ := large_column F hF
    let D := F.submatrix id k.succAbove
    have hf : Floor D t := fun c => ht (c.trans (Fin.succAboveOrderEmb k))
    have hm := lt_of_lt_of_le hp (floor_le_mass hf hd)
    obtain ⟨G,hG,hg⟩ := normalize_floor D hf hm
    have hnorm := H G hG _ hg
    rw [← mul_div_assoc, div_le_iff₀ hm] at hnorm
    have hdM : mass D = 1 - energy F k := deletion_mass F hF k
    have hb : (n.choose d : ℝ) * ((n : ℝ)+1) =
        ((n+1).choose d : ℝ) * ((n : ℝ)+1-d) := by
      have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_mul_succ_eq n d)
      push_cast [Nat.cast_sub (by omega : d ≤ n+1)] at h
      exact h
    have hn : (0 : ℝ) < n+1 := by positivity
    have hc : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hd
    have hpos : (0 : ℝ) < (n+1).choose d := by exact_mod_cast Nat.choose_pos (by omega : d ≤ n+1)
    have hbound : mass D * ((n : ℝ)+1) ≤ ((n : ℝ)+1-d) := by
      rw [hdM]
      have he := (div_le_iff₀ hn).mp hk
      linarith
    apply (le_of_mul_le_mul_left (a := (n.choose d : ℝ)) _ hc)
    calc
      (n.choose d : ℝ) * (((n+1).choose d : ℝ) * t) =
          ((n+1).choose d : ℝ) * ((n.choose d : ℝ) * t) := by ring
      _ ≤ ((n+1).choose d : ℝ) * (5/6 * mass D) := by gcongr
      _ ≤ (n.choose d : ℝ) * (5/6) := by
        apply (le_of_mul_le_mul_right (a := ((n : ℝ)+1)) _ hn)
        calc
          _ = ((n+1).choose d : ℝ) * (5/6) * (mass D * ((n : ℝ)+1)) := by ring
          _ ≤ ((n+1).choose d : ℝ) * (5/6) * ((n : ℝ)+1-d) := by gcongr
          _ = _ := by linear_combination -(5/6) * hb
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt hp)).trans (by norm_num)

end CeilingProof
