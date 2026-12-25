import CenteredTwoRow.Regular
import CenteredTwoRow.Signing
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
Centered frames: the signing criterion, the power-of-two law, the attained maximum, and the witness at `n = 6`.
-/
namespace CenteredTwoRow.Pf
open Matrix Real

variable {n : ℕ}

/-! ### Centered frames and signings -/

theorem mulVec_one_apply (F : Matrix (Fin 2) (Fin n) ℝ) (i : Fin 2) :
    (F *ᵥ fun _ => (1 : ℝ)) i = ∑ k, F i k := by
  simp [Matrix.mulVec, dotProduct]

theorem centered_iff (F : Matrix (Fin 2) (Fin n) ℝ) :
    F ∈ centered n ↔ F ∈ parseval ℝ 2 n ∧ ∑ k, F 0 k = 0 ∧ ∑ k, F 1 k = 0 := by
  refine and_congr_right fun _ => ?_
  rw [funext_iff, Fin.forall_fin_two, mulVec_one_apply, mulVec_one_apply]
  rfl

theorem sqrt_ne (hn : 0 < n) : √(2 / (n : ℝ)) ≠ 0 := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact (Real.sqrt_pos.2 (by positivity)).ne'

/-- A signing with sum zero gives a centered frame with least squared minor `ν n`. -/
theorem attained_of_signing (hn : 2 ≤ n) {ε : Fin n → ℝ} (hε : IsSigning ε) (h : SignedSumZero n ε) :
    ∃ F ∈ centered n, least F = nu n := by
  refine ⟨signed ε (regFrame n), (centered_iff _).2 ⟨signed_parseval hε (regFrame_parseval hn), ?_, ?_⟩, ?_⟩
  · have : ∀ k : Fin n, signed ε (regFrame n) 0 k = √(2 / n) * (ε k * cos (π * (k : ℕ) / n)) := fun k => by
      rw [signed_apply, regFrame_zero]; ring
    simp only [this, ← Finset.mul_sum]
    rw [h.1, mul_zero]
  · have : ∀ k : Fin n, signed ε (regFrame n) 1 k = √(2 / n) * (ε k * sin (π * (k : ℕ) / n)) := fun k => by
      rw [signed_apply, regFrame_one]; ring
    simp only [this, ← Finset.mul_sum]
    rw [h.2, mul_zero]
  · rw [signed_least hε, regFrame_least hn]

/-- An orthogonal matrix, a reordering and signs: the columns sum to zero only if a signed sum of the original does. -/
theorem sum_zero_of_form {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R * Rᵀ = 1) (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℝ)
    {F G : Matrix (Fin 2) (Fin n) ℝ} (hF : ∀ i k, F i k = ε k * (R * G) i (σ k)) (h : ∀ i, ∑ k, F i k = 0) (i : Fin 2) :
    ∑ k, ε (σ.symm k) * G i k = 0 := by
  let v : Fin 2 → ℝ := fun j => ∑ k, ε (σ.symm k) * G j k
  have hv : R *ᵥ v = 0 := by
    funext a
    rw [Pi.zero_apply, ← h a, ← Equiv.sum_comp σ.symm]
    simp only [Matrix.mulVec, dotProduct, v, hF, Matrix.mul_apply, Fin.sum_univ_two, Finset.mul_sum,
      ← Finset.sum_add_distrib, Equiv.apply_symm_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hR' : Rᵀ * R = 1 := mul_eq_one_comm.1 hR
  have : v = 0 := by rw [← Matrix.one_mulVec v, ← hR', ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  exact congrFun this i

theorem signing_of_attained {F : Matrix (Fin 2) (Fin n) ℝ} (hF : F ∈ centered n) (hL : least F = nu n) :
    ∃ ε : Fin n → ℝ, IsSigning ε ∧ SignedSumZero n ε := by
  obtain ⟨hP, h0, h1⟩ := (centered_iff F).1 hF
  have hn := two_le_of_parseval F hP
  obtain ⟨R, σ, ε, hR, hε, hform⟩ := equality_case F hP hL
  have key := sum_zero_of_form hR σ ε hform (Fin.forall_fin_two.2 ⟨h0, h1⟩)
  refine ⟨fun k => ε (σ.symm k), fun k => hε _, ?_, ?_⟩
  · have : ∀ k : Fin n, ε (σ.symm k) * regFrame n 0 k = √(2 / n) * (ε (σ.symm k) * cos (π * (k : ℕ) / n)) := fun k => by
      rw [regFrame_zero]; ring
    have h := key 0
    simp only [this, ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left (sqrt_ne (by omega))
  · have : ∀ k : Fin n, ε (σ.symm k) * regFrame n 1 k = √(2 / n) * (ε (σ.symm k) * sin (π * (k : ℕ) / n)) := fun k => by
      rw [regFrame_one]; ring
    have h := key 1
    simp only [this, ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left (sqrt_ne (by omega))

theorem attained_iff_signing (hn : 2 ≤ n) :
    (∃ F ∈ centered n, least F = nu n) ↔ ∃ ε : Fin n → ℝ, IsSigning ε ∧ SignedSumZero n ε :=
  ⟨fun ⟨_, hF, hL⟩ => signing_of_attained hF hL, fun ⟨_, hε, h⟩ => attained_of_signing hn hε h⟩

/-! ### The power-of-two law -/

theorem signing_of_not_two_pow (hn : n ≠ 0) (h : ¬ ∃ a : ℕ, n = 2 ^ a) :
    ∃ ε : Fin n → ℝ, IsSigning ε ∧ SignedSumZero n ε := by
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd hn
  refine signing_of_odd_dvd hm (fun h1 => h ⟨k, by rw [he, h1, mul_one]⟩) ⟨2 ^ k, by rw [he, mul_comm]⟩

theorem law (hn : 2 ≤ n) : (∃ F ∈ centered n, least F = nu n) ↔ ¬ ∃ a : ℕ, n = 2 ^ a := by
  rw [attained_iff_signing hn]
  constructor
  · rintro ⟨ε, hε, h⟩ ⟨a, ha⟩
    exact no_signing ha ε hε h
  · exact signing_of_not_two_pow (by omega)

theorem lt_nu {a : ℕ} (hn : n = 2 ^ a) (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F ∈ centered n) : least F < nu n := by
  refine lt_of_le_of_ne (upper_bound F hF.1) fun h => ?_
  obtain ⟨ε, hε, h0⟩ := signing_of_attained hF h
  exact no_signing hn ε hε h0

/-! ### The maximum is attained -/

theorem continuous_entry (i : Fin 2) (k : Fin n) : Continuous fun F : Matrix (Fin 2) (Fin n) ℝ => F i k :=
  continuous_id.matrix_elem i k

theorem continuous_least : Continuous (least : Matrix (Fin 2) (Fin n) ℝ → ℝ) := by
  rcases isEmpty_or_nonempty (Fin 2 ↪o Fin n) with h | h
  · have : (least : Matrix (Fin 2) (Fin n) ℝ → ℝ) = fun _ => 0 := funext fun F => Real.iInf_of_isEmpty _
    rw [this]; exact continuous_const
  · have : (least : Matrix (Fin 2) (Fin n) ℝ → ℝ) =
        fun F => Finset.univ.inf' Finset.univ_nonempty fun c => minor F c :=
      funext fun F => (Finset.inf'_univ_eq_ciInf _).symm
    rw [this]
    refine Continuous.finset_inf'_apply _ fun c _ => ?_
    simp only [minor_two]
    exact (((continuous_entry _ _).mul (continuous_entry _ _)).sub
      ((continuous_entry _ _).mul (continuous_entry _ _))).pow 2

theorem isCompact_centered : IsCompact (centered n) := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin n => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine IsCompact.of_isClosed_subset hbox ?_ ?_
  · have : (centered n) = {F | ∑ k, F 0 k * F 0 k = 1} ∩ ({F | ∑ k, F 0 k * F 1 k = 0} ∩ ({F | ∑ k, F 1 k * F 1 k = 1} ∩
        ({F | ∑ k, F 0 k = 0} ∩ {F | ∑ k, F 1 k = 0}))) := by
      ext F
      rw [centered_iff, parseval_iff]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rw [this]
    have hq : ∀ i j : Fin 2, Continuous fun F : Matrix (Fin 2) (Fin n) ℝ => ∑ k, F i k * F j k := fun i j =>
      continuous_finsetSum _ fun k _ => (continuous_entry i k).mul (continuous_entry j k)
    have hl : ∀ i : Fin 2, Continuous fun F : Matrix (Fin 2) (Fin n) ℝ => ∑ k, F i k := fun i =>
      continuous_finsetSum _ fun k _ => continuous_entry i k
    exact (isClosed_eq (hq 0 0) continuous_const).inter ((isClosed_eq (hq 0 1) continuous_const).inter
      ((isClosed_eq (hq 1 1) continuous_const).inter ((isClosed_eq (hl 0) continuous_const).inter
        (isClosed_eq (hl 1) continuous_const))))
  · intro F hF i _ k _
    obtain ⟨h0, -, h1⟩ := (parseval_iff F).1 hF.1
    have hrow : ∑ k, F i k * F i k = 1 := by fin_cases i <;> assumption
    have : F i k * F i k ≤ 1 := by
      rw [← hrow]
      exact Finset.single_le_sum (f := fun k => F i k * F i k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ k)
    exact ⟨by nlinarith, by nlinarith⟩

/-- Rows `(1, -1, 0, …)/√2` and `(1, 1, -2, 0, …)/√6`. -/
noncomputable def padFrame (m : ℕ) : Matrix (Fin 2) (Fin (m + 3)) ℝ :=
  Matrix.of ![Fin.cons (1 / √2) (Fin.cons (-(1 / √2)) (Fin.cons 0 fun _ => 0)),
    Fin.cons (1 / √6) (Fin.cons (1 / √6) (Fin.cons (-(2 / √6)) fun _ => 0))]

theorem padFrame_centered (m : ℕ) : padFrame m ∈ centered (m + 3) := by
  have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h6 : √(6 : ℝ) * √6 = 6 := Real.mul_self_sqrt (by norm_num)
  have e2 : 1 / √(2 : ℝ) * (1 / √2) = 1 / 2 := by rw [div_mul_div_comm, h2, one_mul]
  have e6 : 1 / √(6 : ℝ) * (1 / √6) = 1 / 6 := by rw [div_mul_div_comm, h6, one_mul]
  have hz : ∀ (g : Fin 2 → Fin (m + 3) → ℝ) (i : Fin 2), (Matrix.of g) i = g i := fun _ _ => rfl
  rw [centered_iff, parseval_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [padFrame, hz, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  · linear_combination 2 * e2
  · ring
  · linear_combination 6 * e6
  · ring
  · ring

theorem max_attained (hn : 3 ≤ n) : ∃ F ∈ centered n, IsMaxOn least (centered n) F := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact isCompact_centered.exists_isMaxOn ⟨_, padFrame_centered m⟩ continuous_least.continuousOn

theorem sup_lt {a : ℕ} (hn : n = 2 ^ a) : ∃ c < nu n, ∀ F ∈ centered n, least F ≤ c := by
  rcases (centered n).eq_empty_or_nonempty with h | h
  · exact ⟨nu n - 1, by linarith, fun F hF => absurd hF (by rw [h]; exact Set.notMem_empty F)⟩
  · obtain ⟨F, hF, hmax⟩ := isCompact_centered.exists_isMaxOn h continuous_least.continuousOn
    exact ⟨least F, lt_nu hn F hF, fun G hG => hmax hG⟩

/-! ### The witness at `n = 6` -/

theorem nu_six_value : nu 6 = 1 / 36 := by
  rw [nu, Nat.cast_ofNat, Real.sin_pi_div_six]; norm_num

theorem sixFrame_centered : sixFrame ∈ centered 6 := by
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [centered_iff, parseval_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [sixFrame, Fin.sum_univ_six] <;> ring_nf <;> norm_num [h3]

/-- 36 times the squared minors of `sixFrame`. -/
def tab (i j : Fin 6) : ℕ := ![0, 1, 3, 4, 3, 1] (j - i)

theorem sixFrame_minor_sq (i j : Fin 6) (hij : i < j) :
    (sixFrame 0 i * sixFrame 1 j - sixFrame 0 j * sixFrame 1 i) ^ 2 = (tab i j : ℝ) / 36 := by
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : √(3 : ℝ) ^ 4 = 9 := by rw [show 4 = 2 * 2 from rfl, pow_mul, h3]; norm_num
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | (simp [sixFrame, tab]; ring_nf; norm_num [h3, h4])

theorem sixFrame_minor (c : Fin 2 ↪o Fin 6) : minor sixFrame c = (tab (c 0) (c 1) : ℝ) / 36 := by
  rw [minor_two, sixFrame_minor_sq _ _ (emb_lt c)]

theorem one_le_tab : ∀ i j : Fin 6, i < j → 1 ≤ tab i j := by decide

theorem sixFrame_least : least sixFrame = 1 / 36 := by
  obtain ⟨c, h0, h1⟩ := exists_pair (show (0 : Fin 6) < 1 by decide)
  have : Nonempty (Fin 2 ↪o Fin 6) := ⟨c⟩
  refine le_antisymm ((least_le_minor _ c).trans_eq ?_) (le_ciInf fun d => ?_)
  · rw [sixFrame_minor, h0, h1, show tab 0 1 = 1 from rfl, Nat.cast_one]
  · have : (1 : ℝ) ≤ tab (d 0) (d 1) := by exact_mod_cast one_le_tab _ _ (emb_lt d)
    rw [sixFrame_minor]
    linarith

/-- Column pairs as pairs `i < j`. -/
theorem ncard_pairs (S : Set (Fin 2 ↪o Fin n)) (T : Finset (Fin n × Fin n))
    (h : ∀ c : Fin 2 ↪o Fin n, c ∈ S ↔ (c 0, c 1) ∈ T) (hT : ∀ p ∈ T, p.1 < p.2) : S.ncard = T.card := by
  have hinj : Function.Injective fun c : Fin 2 ↪o Fin n => (c 0, c 1) := by
    intro c d hcd
    obtain ⟨h0, h1⟩ := Prod.mk.inj hcd
    ext i
    fin_cases i
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1
  have himg : (fun c : Fin 2 ↪o Fin n => (c 0, c 1)) '' S = T := by
    ext ⟨i, j⟩
    constructor
    · rintro ⟨c, hc, hp⟩
      rw [← hp]; exact (h c).1 hc
    · intro hp
      obtain ⟨c, h0, h1⟩ := exists_pair (hT _ hp)
      have e : (c 0, c 1) = (i, j) := by rw [h0, h1]
      exact ⟨c, (h c).2 (by rw [e]; exact hp), e⟩
  rw [← Set.ncard_image_of_injective S hinj, himg, Set.ncard_coe_finset]

theorem sixFrame_ties : {c : Fin 2 ↪o Fin 6 | minor sixFrame c = least sixFrame}.ncard = 6 := by
  rw [ncard_pairs _ (Finset.univ.filter fun p : Fin 6 × Fin 6 => p.1 < p.2 ∧ tab p.1 p.2 = 1)]
  · decide
  · intro c
    rw [Set.mem_ofPred_eq, sixFrame_least, sixFrame_minor, Finset.mem_filter]
    constructor
    · intro h
      refine ⟨Finset.mem_univ _, emb_lt c, ?_⟩
      have : (tab (c 0) (c 1) : ℝ) = 1 := by linarith
      exact_mod_cast this
    · rintro ⟨-, -, h⟩
      rw [h, Nat.cast_one]
  · intro p hp
    exact (Finset.mem_filter.1 hp).2.1

end CenteredTwoRow.Pf
