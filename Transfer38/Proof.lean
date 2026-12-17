/-
Transfer38/Proof.lean: proofs of the statements of `Transfer38/Statement.lean`.

Part 1, complementation. A d × (d+e) Parseval frame F has an e × (d+e) Parseval frame G whose readings are those
of F on complementary column sets (`CeilingProof.complementary_frame`, FramesCeiling, the Naimark complement).
Consequences: the second moments agree, the Sharp Moment theorem (SharpMoment38, imported unchanged) holds for
5 × 8 frames, and M_C(d,n) = M_C(n-d,n).

Part 2, the (d, n) transfer. The induction of FramesCeiling (`CeilingProof.at_rank`, constant 5/6) is rerun with
an arbitrary nonnegative constant c and the base case (3,8): complementation (`dual`), deletion of the heaviest
column with whitening (`deletion`), and their composite `link`. The proofs of `dual_le` and `deletion_le` are
those of `CeilingProof.dual` and `CeilingProof.deletion` with 5/6 replaced by c.
-/
import Transfer38.Statement
import FramesCeiling.ComplementaryMinors
import FramesCeiling.Objective
import FramesCeiling.Deletion
import FramesCeiling.Normalization
import SharpMoment38.Release
import Mathlib.Tactic

namespace Transfer38
open Matrix Finset FramesCeiling CeilingProof

/-- A squared minor depends only on the set of columns chosen. -/
theorem minorSq_range {d n : ℕ} (F : Mat d n) (s s' : Fin d ↪ Fin n) (h : Set.range s = Set.range s') :
    minorSq F s = minorSq F s' := by
  let σ : Fin d ≃ Fin d := (Equiv.ofInjective s s.injective).trans
    ((Equiv.setCongr h).trans (Equiv.ofInjective s' s'.injective).symm)
  have hσ : ∀ i, s' (σ i) = s i := by
    intro i
    have h1 := congrArg Subtype.val (show (Equiv.ofInjective s' s'.injective) (σ i) =
      Equiv.setCongr h ((Equiv.ofInjective s s.injective) i) by simp [σ])
    simpa using h1
  have hm : F.submatrix id s = (F.submatrix id s').submatrix id σ := by
    ext i j
    simp [hσ]
  unfold minorSq
  rw [hm, Matrix.det_permute', norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

/-- The reading of a d-set is the squared minor of its increasing enumeration. -/
theorem qd_eq_minorSq {d n : ℕ} (F : Mat d n) (S : Finset (Fin n)) (h : S.card = d) :
    qd F S = minorSq F (S.orderEmbOfFin h) := by
  unfold qd minorSq
  rw [dif_pos h, Complex.normSq_eq_norm_sq]

/-- The output of `complementary_frame` is complementary in the sense of the pinned statement. -/
theorem complementary_of_frame {d e : ℕ} (F : Mat d (d + e)) (G : Mat e (d + e))
    (h : ∀ c : Fin e ↪ Fin (d + e), ∃ s : Fin d ↪ Fin (d + e),
      Set.range s = (Set.range c)ᶜ ∧ minorSq G c = minorSq F s) :
    Complementary G F := by
  intro T hT
  have hTc : Tᶜ.card = d := by
    rw [Finset.card_compl, Fintype.card_fin, hT]
    omega
  obtain ⟨s, hs, hm⟩ := h (T.orderEmbOfFin hT).toEmbedding
  rw [qd_eq_minorSq G T hT, qd_eq_minorSq F Tᶜ hTc]
  have e1 : minorSq G (T.orderEmbOfFin hT) = minorSq G (T.orderEmbOfFin hT).toEmbedding := rfl
  have e2 : minorSq F (Tᶜ.orderEmbOfFin hTc) = minorSq F (Tᶜ.orderEmbOfFin hTc).toEmbedding := rfl
  rw [e1, e2, hm]
  apply minorSq_range
  rw [hs]
  simp [Finset.range_orderEmbOfFin, Finset.coe_compl]

/-- Complementary frames have the same second moment. -/
theorem moment_eq_of_compl {d e n : ℕ} (hn : d + e = n) (G : Matrix (Fin e) (Fin n) ℂ)
    (F : Matrix (Fin d) (Fin n) ℂ) (h : Complementary G F) : momentd G = momentd F := by
  unfold momentd
  refine Finset.sum_bij' (fun T _ => Tᶜ) (fun S _ => Sᶜ) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powersetCard] at hT ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hT.2]
    omega
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hS.2]
    omega
  · intro T _
    simp
  · intro S _
    simp
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [h T hT.2]

/-- For three rows, `momentd` is SharpMoment38's `moment2`. -/
theorem momentd_three {n : ℕ} (Φ : Matrix (Fin 3) (Fin n) ℂ) : momentd Φ = SharpMoment38.moment2 Φ := rfl

theorem complement_five_three_proof : complement_five_three := by
  intro F hF
  obtain ⟨G, hG, h⟩ := complementary_frame (d := 5) (e := 3) F hF
  exact ⟨G, hG, complementary_of_frame (d := 5) (e := 3) F G h⟩

theorem complement_three_five_proof : complement_three_five := by
  intro F hF
  obtain ⟨G, hG, h⟩ := complementary_frame (d := 3) (e := 5) F hF
  exact ⟨G, hG, complementary_of_frame (d := 3) (e := 5) F G h⟩

theorem moment58_lower_proof : moment58_lower := by
  intro Φ hΦ
  obtain ⟨G, hG, h⟩ := complement_five_three_proof Φ hΦ
  rw [← moment_eq_of_compl (by norm_num) G Φ h, momentd_three]
  exact SharpMoment38.Release.sharpMomentLowerBound G hG

theorem moment58_min_proof : moment58_min := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Φ, hΦ, hm⟩ := SharpMoment38.Release.sharpMomentMin.1
    obtain ⟨G, hG, h⟩ := complement_three_five_proof Φ hΦ
    refine ⟨G, hG, ?_⟩
    rw [moment_eq_of_compl (by norm_num) G Φ h, momentd_three, hm]
  · rintro m ⟨Φ, hΦ, rfl⟩
    exact moment58_lower_proof Φ hΦ

theorem moment58_equality_proof : moment58_equality := by
  intro Φ G hΦ hG h
  rw [← moment_eq_of_compl (by norm_num) G Φ h, momentd_three]
  exact SharpMoment38.Release.sharpMomentEquality G hG

/-- Feasible floors pass to the complementary rank. -/
theorem floors_compl {d n : ℕ} (hd : d ≤ n) : floors ℂ d n ⊆ floors ℂ (n - d) n := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_sub_cancel_left]
  rintro t ⟨F, hF, hFt⟩
  obtain ⟨G, hG, h⟩ := complementary_frame F hF
  refine ⟨G, hG, fun c => ?_⟩
  obtain ⟨s, _, hm⟩ := h c.toEmbedding
  have hfl : Floor F t := hFt
  exact (floor_injective hfl s).trans_eq hm.symm

theorem M_compl_proof : M_compl := by
  intro d n hd
  have h1 := floors_compl (d := d) (n := n) hd
  have h2 := floors_compl (d := n - d) (n := n) (Nat.sub_le n d)
  rw [Nat.sub_sub_self hd] at h2
  unfold M
  rw [Set.Subset.antisymm h1 h2]

theorem five_eight_proof : five_eight := by
  have hM : M ℂ 5 8 = M ℂ 3 8 := M_compl_proof 5 8 (by norm_num)
  refine ⟨hM, ?_⟩
  unfold rho
  rw [hM]
  norm_num [Nat.choose]


/-! ## Part 2: the (d, n) transfer -/
/-- Every d × n Parseval frame with floor t has C(n,d) · t ≤ c. -/
def AtRankLe (c : ℝ) (d n : ℕ) : Prop := ∀ (F : Mat d n), F * Fᴴ = 1 →
  ∀ t : ℝ, Floor F t → (n.choose d : ℝ) * t ≤ c

theorem dual_le {c : ℝ} {d n : ℕ} (hd : d ≤ n) (H : AtRankLe c (n - d) n) : AtRankLe c d n := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_sub_cancel_left] at H
  intro F hF t ht
  obtain ⟨G, hG, h⟩ := complementary_frame F hF
  have hg : Floor G t := by
    intro c
    obtain ⟨s, _, hm⟩ := h c.toEmbedding
    exact (floor_injective ht s).trans_eq hm.symm
  have hh := H G hG t hg
  rwa [Nat.choose_symm_of_eq_add (show d + b = b + d by omega)] at hh

theorem deletion_le {c : ℝ} (hc0 : 0 ≤ c) {d n : ℕ} (hd : d ≤ n) (H : AtRankLe c d n) :
    AtRankLe c d (n + 1) := by
  intro F hF t ht
  by_cases hp : 0 < t
  · obtain ⟨k, hk⟩ := large_column F hF
    let D := F.submatrix id k.succAbove
    have hf : Floor D t := fun c => ht (c.trans (Fin.succAboveOrderEmb k))
    have hm := lt_of_lt_of_le hp (floor_le_mass hf hd)
    obtain ⟨G, hG, hg⟩ := normalize_floor D hf hm
    have hnorm := H G hG _ hg
    rw [← mul_div_assoc, div_le_iff₀ hm] at hnorm
    have hdM : mass D = 1 - energy F k := deletion_mass F hF k
    have hb : (n.choose d : ℝ) * ((n : ℝ) + 1) =
        ((n + 1).choose d : ℝ) * ((n : ℝ) + 1 - d) := by
      have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_mul_succ_eq n d)
      push_cast [Nat.cast_sub (by omega : d ≤ n + 1)] at h
      exact h
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hc : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hd
    have hpos : (0 : ℝ) < (n + 1).choose d := by exact_mod_cast Nat.choose_pos (by omega : d ≤ n + 1)
    have hbound : mass D * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1 - d) := by
      rw [hdM]
      have he := (div_le_iff₀ hn).mp hk
      linarith
    apply (le_of_mul_le_mul_left (a := (n.choose d : ℝ)) _ hc)
    calc
      (n.choose d : ℝ) * (((n + 1).choose d : ℝ) * t) =
          ((n + 1).choose d : ℝ) * ((n.choose d : ℝ) * t) := by ring
      _ ≤ ((n + 1).choose d : ℝ) * (c * mass D) := by gcongr
      _ ≤ (n.choose d : ℝ) * c := by
        apply (le_of_mul_le_mul_right (a := ((n : ℝ) + 1)) _ hn)
        calc
          _ = ((n + 1).choose d : ℝ) * c * (mass D * ((n : ℝ) + 1)) := by ring
          _ ≤ ((n + 1).choose d : ℝ) * c * ((n : ℝ) + 1 - d) := by gcongr
          _ = _ := by linear_combination -c * hb
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt hp)).trans hc0

theorem link_le {c : ℝ} (hc0 : 0 ≤ c) {d n : ℕ} (hd : d ≤ n) (h : AtRankLe c d n) :
    AtRankLe c (d + 1) (n + 1) := by
  apply dual_le (by omega)
  rw [Nat.succ_sub_succ]
  apply deletion_le hc0 (by omega)
  apply dual_le (by omega)
  rwa [Nat.sub_sub_self hd]

/-- The range of the transfer. -/
def InRange (d n : ℕ) : Prop := 3 ≤ d ∧ 3 ≤ n - d ∧ (9 ≤ n ∨ (n = 8 ∧ (d = 3 ∨ d = 5)))

/-- The (d, n) induction from the base case (3,8). -/
theorem at_rank_le {c : ℝ} (hc0 : 0 ≤ c) (h38 : AtRankLe c 3 8) :
    ∀ n d : ℕ, InRange d n → AtRankLe c d n := by
  intro n
  induction n with
  | zero => intro d h; obtain ⟨h1, h2, h3⟩ := h; omega
  | succ n ih =>
    intro d hr
    obtain ⟨h1, h2, h3⟩ := hr
    by_cases h8 : n + 1 = 8
    · have hd : d = 3 ∨ d = 5 := by omega
      rcases hd with rfl | rfl
      · rw [h8]; exact h38
      · rw [h8]; exact dual_le (by norm_num) h38
    · by_cases hA : 3 ≤ n - d ∧ (9 ≤ n ∨ (n = 8 ∧ (d = 3 ∨ d = 5)))
      · exact deletion_le hc0 (by omega) (ih d ⟨h1, hA.1, hA.2⟩)
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        exact link_le hc0 (by omega) (ih d ⟨by omega, by omega, by omega⟩)

/-- A pointwise 3 × 8 bound C(8,3) · t ≤ c is the base case. -/
theorem base_of_pointwise {c : ℝ}
    (h : ∀ F : Matrix (Fin 3) (Fin 8) ℂ, F * Fᴴ = 1 → ((8 : ℕ).choose 3 : ℝ) * minDet F (by norm_num) ≤ c) :
    AtRankLe c 3 8 := by
  intro F hF t ht
  have hm : t ≤ minDet F (by norm_num) := le_min F _ t ht
  have := h F hF
  have hpos : (0 : ℝ) ≤ ((8 : ℕ).choose 3 : ℝ) := by positivity
  calc ((8 : ℕ).choose 3 : ℝ) * t ≤ ((8 : ℕ).choose 3 : ℝ) * minDet F (by norm_num) := by gcongr
    _ ≤ c := this

theorem pointwise_transfer_proof : pointwise_transfer := by
  intro c hc0 h d n hd he hn F hF
  exact at_rank_le hc0 (base_of_pointwise h) n d ⟨hd, he, hn⟩ F hF _ (fun c => min_le F _ c)

/-- 0 is a feasible floor, so M ℂ d n ≥ 0. -/
theorem M_nonneg {d n : ℕ} (hd : d ≤ n) : 0 ≤ M ℂ d n :=
  le_csSup (floors_bddAbove d n hd) ⟨_, coordinate_parseval hd, fun _ => sq_nonneg _⟩

theorem rho_nonneg {d n : ℕ} (hd : d ≤ n) : 0 ≤ rho ℂ d n :=
  mul_nonneg (Nat.cast_nonneg _) (M_nonneg hd)

/-- Every feasible floor t has C(n,d) · t ≤ ρ_C(d,n). -/
theorem atRank_rho {d n : ℕ} (hd : d ≤ n) : AtRankLe (rho ℂ d n) d n := by
  intro F hF t ht
  have : t ≤ M ℂ d n := le_csSup (floors_bddAbove d n hd) ⟨F, hF, ht⟩
  unfold rho
  gcongr

/-- An AtRankLe bound bounds ρ. -/
theorem rho_le_of_atRank {c : ℝ} {d n : ℕ} (hd : d ≤ n) (h : AtRankLe c d n) : rho ℂ d n ≤ c := by
  have hpos : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hd
  have hM : M ℂ d n ≤ c / n.choose d := by
    apply csSup_le (floors_nonempty ℂ d n hd)
    rintro t ⟨F, hF, hFt⟩
    rw [le_div_iff₀ hpos, mul_comm]
    exact h F hF t hFt
  unfold rho
  calc (n.choose d : ℝ) * M ℂ d n ≤ (n.choose d : ℝ) * (c / n.choose d) := by gcongr
    _ = c := by field_simp

theorem rho_transfer_proof : rho_transfer := by
  intro d n hd he hn
  exact rho_le_of_atRank (by omega)
    (at_rank_le (rho_nonneg (by norm_num)) (atRank_rho (by norm_num)) n d ⟨hd, he, hn⟩)

theorem TheoremB_of_A_proof : TheoremB_of_A := by
  intro hA d n hd he hn
  exact (rho_transfer_proof d n hd he hn).trans_lt hA

end Transfer38
