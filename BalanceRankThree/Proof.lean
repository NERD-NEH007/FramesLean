import BalanceRankThree.ProofFrames
import BalanceRankThree.ProofGeneral

/-!
Balance is not sufficient at rank three, from the two frames and the general theorems. Only the pinned definitions and
the pinned `Fintype` instance are used; none of the pinned theorems.
-/
namespace BalanceRankThree.Pf
open Matrix

theorem minor_hex_ne_zero (c : Fin 3 ↪o Fin 6) : minor hexFrame c ≠ 0 :=
  (zero_lt_one.trans_le (one_le_minor_hex c)).ne'

theorem share_hex_lt_share_int : leastShare hexFrame < leastShare intFrame := by
  rw [share_hex, share_int]; norm_num

theorem balance_not_sufficient :
    ∃ F ∈ parseval ℝ 3 6, least F = 1 / 72 ∧
      (∃ w, Balanced F w ∧ (∀ c, minor F c = least F → 0 < w c) ∧ ∀ w', Balanced F w' → w' = w) ∧
      ∃ F' ∈ parseval ℝ 3 6, least F' = 149769 / 5639752 ∧ least F < least F' := by
  obtain ⟨G, hG, hP⟩ := exists_normalization hexFrame (by rw [det_gram_hex]; norm_num)
  obtain ⟨G', hG', hP'⟩ := exists_normalization intFrame (by rw [det_gram_int]; norm_num)
  obtain ⟨hs, ht, hb⟩ := invariant_of_det_ne_zero hexFrame G hG
  obtain ⟨hl, hr⟩ := parseval_case _ hP
  have h1 : least (G * hexFrame) = 1 / 72 := by rw [← hl, hs, share_hex]
  have h2 : least (G' * intFrame) = 149769 / 5639752 := by
    rw [← (parseval_case _ hP').1, leastShare_mul _ _ hG', share_int]
  refine ⟨G * hexFrame, hP, h1, ⟨hexWeight, ?_, fun c hc => ?_, fun w' hw' => ?_⟩, G' * intFrame, hP', h2, ?_⟩
  · exact (hr _).1 ((hb _).2 balanced_hex)
  · rw [hexWeight, if_pos ((ties_hex c).1 ((ht c).1 hc))]; norm_num
  · exact weight_unique w' ((hb _).1 ((hr _).2 hw'))
  · rw [h1, h2]; norm_num

end BalanceRankThree.Pf
