import DeletionMono.Statement
import FramesCeiling.Deletion

/-! Deletion monotonicity. Delete the heaviest column f (|f|² = w ≥ d/n by the trace), whiten the rest
(the library's `CeilingProof.normalize_floor`): every squared minor is divided by det(I − f f*) = 1 − w ≤ (n − d)/n. -/
namespace DeletionMono
open Matrix FramesCeiling CeilingProof

/-- Pointwise step with n = k + 1 columns. -/
theorem floor_step {d k : ℕ} (hd : d ≤ k) (F : Mat d (k+1)) (hF : F * Fᴴ = 1) {t : ℝ} (ht : Floor F t) :
    FeasibleFloor ℂ d k (t * (k+1) / ((k+1 : ℝ) - d)) := by
  have hkd : (0 : ℝ) < (k+1 : ℝ) - d := by
    have : (d : ℝ) ≤ k := by exact_mod_cast hd
    linarith
  by_cases hp : 0 < t
  · obtain ⟨j, hj⟩ := large_column F hF
    let D := F.submatrix id j.succAbove
    have hf : Floor D t := fun c => ht (c.trans (Fin.succAboveOrderEmb j))
    have hm := lt_of_lt_of_le hp (floor_le_mass hf hd)
    obtain ⟨G, hG, hg⟩ := normalize_floor D hf hm
    refine ⟨G, hG, fun c => le_trans ?_ (hg c)⟩
    have hdM : mass D = 1 - energy F j := deletion_mass F hF j
    have hn : (0 : ℝ) < k+1 := by positivity
    have he := (div_le_iff₀ hn).mp hj
    rw [div_le_div_iff₀ hkd hm]
    have hmass : mass D * ((k:ℝ)+1) ≤ (k:ℝ)+1-d := by rw [hdM]; linarith
    nlinarith
  · refine ⟨_, coordinate_parseval hd, fun c => le_trans ?_ (sq_nonneg _)⟩
    have hn : (0 : ℝ) ≤ k+1 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) hn) hkd.le

theorem deletion_floor : Statement.deletion_floor := by
  intro d n _ hn t ⟨F, hF, ht⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := floor_step (by omega : d ≤ k) F hF (t := t) ht
  simpa using h

theorem deletion_monotone : Statement.deletion_monotone := by
  intro d n hd hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hdk : d ≤ k := by omega
  have hkd : (0 : ℝ) < (k+1 : ℝ) - d := by
    have : (d : ℝ) ≤ k := by exact_mod_cast hdk
    linarith
  have hn0 : (0 : ℝ) < k+1 := by positivity
  -- M(d, k+1) ≤ M(d, k) · (k+1-d)/(k+1)
  have key : M ℂ d (k+1) ≤ M ℂ d k * (((k:ℝ)+1-d) / ((k:ℝ)+1)) := by
    apply csSup_le (floors_nonempty ℂ d (k+1) (by omega))
    intro t ⟨F, hF, ht⟩
    have hfe := floor_step hdk F hF (t := t) ht
    have hle : t * (k+1) / ((k+1 : ℝ) - d) ≤ M ℂ d k := le_csSup (floors_bddAbove d k hdk) hfe
    rw [div_le_iff₀ hkd] at hle
    rw [mul_div_assoc', le_div_iff₀ hn0]
    linarith
  have hb : (k.choose d : ℝ) * ((k : ℝ)+1) = ((k+1).choose d : ℝ) * ((k : ℝ)+1-d) := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_mul_succ_eq k d)
    push_cast [Nat.cast_sub (by omega : d ≤ k+1)] at h
    exact h
  have hc : (0 : ℝ) ≤ (k+1).choose d := by positivity
  calc ((k+1).choose d : ℝ) * M ℂ d (k+1)
      ≤ ((k+1).choose d : ℝ) * (M ℂ d k * (((k:ℝ)+1-d) / ((k:ℝ)+1))) := mul_le_mul_of_nonneg_left key hc
    _ = (k.choose d : ℝ) * M ℂ d k := by
        field_simp
        linear_combination (M ℂ d k) * hb.symm
