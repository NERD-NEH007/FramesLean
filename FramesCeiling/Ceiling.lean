import FramesCeiling.Link
import FramesCeiling.Deletion
import FramesCeiling.ComplementaryMinors
import BaseFive.Release

/-! The pointwise complex five-sixths bound and its supremum corollary (Theorem B). -/
namespace CeilingProof
open FramesCeiling

theorem base_two : AtRank 2 5 := by
  intro F hF t ht
  have hu := BaseFive.upper F hF t ht
  norm_num [Nat.choose] at *
  linarith

theorem link {d n} (hd : d ≤ n) (h : AtRank d n) : AtRank (d+1) (n+1) :=
  link_transfer hd (fun _ _ => dual) (fun _ _ => deletion) h

theorem at_rank (d n : ℕ) (hd : 2 ≤ d) (he : 2 ≤ n-d) (hn : 5 ≤ n) : AtRank d n := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    by_cases h5 : n = 4
    · subst n
      have hh : d=2 ∨ d=3 := by omega
      rcases hh with rfl | rfl
      · exact base_two
      · exact dual (by decide +kernel) base_two
    · by_cases hdel : 2 ≤ n-d
      · exact deletion (by omega) (ih d hd hdel (by omega))
      · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        exact link (by omega) (ih d (by omega) (by omega) (by omega))

theorem complex_ceiling : ComplexCeiling := by
  intro d n hd he hn F hF
  exact at_rank d n hd he hn F hF _ (min_le F (by omega))

theorem complex_floor_ceiling : FloorCeiling ℂ := (floor_equivalence ℂ).mp complex_ceiling

theorem complex_sup_ceiling : SupCeiling ℂ :=
  sup_bridge ℂ complex_ceiling (floors_nonempty ℂ) floors_bddAbove

end CeilingProof
