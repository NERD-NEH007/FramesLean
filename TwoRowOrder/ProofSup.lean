import TwoRowOrder.ProofLower
import TwoRowOrder.ProofUpper
import TwoRowOrder.ProofCap
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Compact

/-! The supremum `M n`: attained, and the two bounds. -/
namespace TwoRowOrder.Work
open Matrix

variable {n : ℕ}

theorem least_le_pf (F : Matrix (Fin 2) (Fin n) ℂ) (hF : F ∈ parseval ℂ 2 n) :
    least F ≤ 16 * ((n : ℝ) - 1) / (n : ℝ) ^ 4 :=
  least_le_of_cap (fun s u ρ => cap_packing_pf s u ρ) F hF

theorem continuous_least (hn : 2 ≤ n) : Continuous (least : Matrix (Fin 2) (Fin n) ℂ → ℝ) := by
  have := nonempty_emb hn
  have : (least : Matrix (Fin 2) (Fin n) ℂ → ℝ) =
      fun F => Finset.univ.inf' Finset.univ_nonempty fun c : Fin 2 ↪o Fin n => minor F c := by
    ext F; rw [Finset.inf'_univ_eq_ciInf]; rfl
  rw [this]
  refine Continuous.finset_inf'_apply _ fun c _ => ?_
  unfold minor
  exact ((continuous_id.matrix_submatrix _ _).matrix_det.norm).pow 2

theorem isCompact_parseval : IsCompact (parseval ℂ 2 n) := by
  have hc : IsClosed (parseval ℂ 2 n) :=
    isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose) continuous_const
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : Fin 2 => isCompact_univ_pi fun _ : Fin n =>
    isCompact_closedBall (0 : ℂ) 2) hc ?_
  intro F hF i _ j _
  have h := ((mem_parseval_iff_pf F).1 hF).1
  have h1 : energy (column F j) ≤ 2 := by
    rw [← h]; exact Finset.single_le_sum (fun k _ => energy_nonneg (column F k)) (Finset.mem_univ j)
  have h2 : Complex.normSq (F i j) ≤ 2 := by
    refine le_trans ?_ h1
    have a := Complex.normSq_nonneg (F 0 j)
    have b := Complex.normSq_nonneg (F 1 j)
    change _ ≤ Complex.normSq (F 0 j) + Complex.normSq (F 1 j)
    fin_cases i
    · change Complex.normSq (F 0 j) ≤ _; linarith
    · change Complex.normSq (F 1 j) ≤ _; linarith
  rw [Complex.normSq_eq_norm_sq] at h2
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg (F i j)]

theorem M_attained_pf (hn : 2 ≤ n) : ∃ F ∈ parseval ℂ 2 n, least F = M n := by
  obtain ⟨F, hF, -⟩ := exists_frame_ge_pf hn
  obtain ⟨G, hG, hm⟩ := isCompact_parseval.exists_sSup_image_eq ⟨F, hF⟩ (continuous_least hn).continuousOn
  exact ⟨G, hG, hm.symm⟩

/-- The two bounds, with the upper one from the cap-packing inequality as a hypothesis. -/
theorem M_bounds_of_cap (cap : CapPacking) (hn : 2 ≤ n) :
    2 / (n : ℝ) ^ 3 ≤ M n ∧ M n ≤ 16 * ((n : ℝ) - 1) / (n : ℝ) ^ 4 := by
  obtain ⟨F, hF, -, h⟩ := exists_frame_ge_pf hn
  obtain ⟨G, hG, hm⟩ := M_attained_pf hn
  have hb : BddAbove (least '' parseval ℂ 2 n) :=
    ⟨16 * ((n : ℝ) - 1) / (n : ℝ) ^ 4, by rintro _ ⟨H, hH, rfl⟩; exact least_le_of_cap cap H hH⟩
  exact ⟨h.trans (le_csSup hb ⟨F, hF, rfl⟩), hm ▸ least_le_of_cap cap G hG⟩

theorem M_bounds_pf (hn : 2 ≤ n) :
    2 / (n : ℝ) ^ 3 ≤ M n ∧ M n ≤ 16 * ((n : ℝ) - 1) / (n : ℝ) ^ 4 :=
  M_bounds_of_cap (fun s u ρ => cap_packing_pf s u ρ) hn

theorem M_two_pf : M 2 = 1 ∧ 16 * ((2 : ℝ) - 1) / (2 : ℝ) ^ 4 = 1 := by
  obtain ⟨G, hG, hm⟩ := M_attained_pf (n := 2) le_rfl
  exact ⟨hm ▸ M_two_minor G hG, by norm_num⟩

end TwoRowOrder.Work
