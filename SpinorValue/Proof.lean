import SpinorValue.Statement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
Proofs of the twelve statements of `SpinorValue/Statement.lean`. Only the definitions of that file are used, none of
its theorems; every result proved here carries the suffix `_pf`.
-/
namespace SpinorValue.Proof
open Finset

variable {K : Type*} [Field K] {n : ℕ}

/-! ### Signs -/

lemma sgn_mul_self (T : Finset (Fin n)) (i : Fin n) : (sgn T i : K) * sgn T i = 1 := by
  unfold sgn
  rw [← mul_pow]
  simp

lemma sgn_insert {T : Finset (Fin n)} {i j : Fin n} (hj : j ∉ T) :
    (sgn (insert j T) i : K) = (if j < i then -1 else 1) * sgn T i := by
  unfold sgn
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hj]), pow_succ]
    ring
  · simp

lemma sgn_erase {T : Finset (Fin n)} {i j : Fin n} (hj : j ∈ T) :
    (sgn (T.erase j) i : K) = (if j < i then -1 else 1) * sgn T i := by
  have h := sgn_insert (K := K) (i := i) (Finset.notMem_erase j T)
  rw [Finset.insert_erase hj] at h
  rw [h]
  split_ifs <;> ring

/-! ### The operators -/

lemma create_create (i j : Fin n) (ψ : Finset (Fin n) → K) :
    create i (create j ψ) + create j (create i ψ) = 0 := by
  funext T
  simp only [create, Pi.add_apply, Pi.zero_apply]
  by_cases hij : i = j
  · subst hij; simp
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj, hij, Ne.symm hij]
  rw [sgn_erase hi, sgn_erase hj, Finset.erase_right_comm]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, h.not_gt, if_true, if_false]; ring
  · simp only [h, h.not_gt, if_true, if_false]; ring

lemma annih_annih (i j : Fin n) (ψ : Finset (Fin n) → K) :
    annih i (annih j ψ) + annih j (annih i ψ) = 0 := by
  funext T
  simp only [annih, Pi.add_apply, Pi.zero_apply]
  by_cases hij : i = j
  · subst hij; simp
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj, hij, Ne.symm hij]
  rw [sgn_insert hi, sgn_insert hj, Finset.insert_comm]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, h.not_gt, if_true, if_false]; ring
  · simp only [h, h.not_gt, if_true, if_false]; ring

lemma annih_create (i j : Fin n) (ψ : Finset (Fin n) → K) :
    annih i (create j ψ) + create j (annih i ψ) = if i = j then ψ else 0 := by
  funext T
  by_cases hij : i = j
  · subst hij
    simp only [annih, create, Pi.add_apply, if_true]
    by_cases hi : i ∈ T
    · simp only [hi, if_true, Finset.notMem_erase, if_false, Finset.insert_erase hi, sgn_erase hi, lt_irrefl]
      linear_combination ψ T * sgn_mul_self (K := K) T i
    · simp only [hi, if_false, Finset.mem_insert_self, if_true, Finset.erase_insert hi, sgn_insert hi, lt_irrefl]
      linear_combination ψ T * sgn_mul_self (K := K) T i
  · simp only [annih, create, Pi.add_apply, if_neg hij, Pi.zero_apply]
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj, hij, Ne.symm hij]
    rw [sgn_insert hi, sgn_erase hj, Finset.erase_insert_of_ne hij]
    rcases lt_or_gt_of_ne hij with h | h
    · simp only [h, h.not_gt, if_true, if_false]; ring
    · simp only [h, h.not_gt, if_true, if_false]; ring

theorem car_pf (i j : Fin n) (ψ : Finset (Fin n) → K) :
    create i (create j ψ) + create j (create i ψ) = 0 ∧
      annih i (annih j ψ) + annih j (annih i ψ) = 0 ∧
      annih i (create j ψ) + create j (annih i ψ) = if i = j then ψ else 0 :=
  ⟨create_create i j ψ, annih_annih i j ψ, annih_create i j ψ⟩

theorem adjoint_pf (i : Fin n) (φ ψ : Finset (Fin n) → K) :
    ∑ T, φ T * annih i ψ T = ∑ T, create i φ T * ψ T := by
  have h1 : ∑ T, φ T * annih i ψ T
      = ∑ T ∈ univ.filter (fun T : Finset (Fin n) => i ∉ T), φ T * (sgn T i * ψ (insert i T)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases h : i ∈ T <;> simp [annih, h]
  have h2 : ∑ T, create i φ T * ψ T
      = ∑ T ∈ univ.filter (fun T : Finset (Fin n) => i ∈ T), sgn T i * φ (T.erase i) * ψ T := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases h : i ∈ T <;> simp [create, h]
  rw [h1, h2]
  refine Finset.sum_nbij' (fun T => insert i T) (fun T => T.erase i) ?_ ?_ ?_ ?_ ?_
  · intro T _; simp
  · intro T _; simp
  · intro T hT; exact Finset.erase_insert (by simpa using hT)
  · intro T hT; exact Finset.insert_erase (by simpa using hT)
  · intro T hT
    have hT' : i ∉ T := by simpa using hT
    simp only [Finset.erase_insert hT', sgn_insert hT', lt_irrefl, if_false]
    ring

/-- `create i` as a linear map. -/
def createL (i : Fin n) : (Finset (Fin n) → K) →ₗ[K] (Finset (Fin n) → K) where
  toFun := create i
  map_add' x y := by funext T; by_cases h : i ∈ T <;> simp [create, h, mul_add]
  map_smul' c x := by funext T; by_cases h : i ∈ T <;> simp [create, h, mul_left_comm]

/-- `annih i` as a linear map. -/
def annihL (i : Fin n) : (Finset (Fin n) → K) →ₗ[K] (Finset (Fin n) → K) where
  toFun := annih i
  map_add' x y := by funext T; by_cases h : i ∈ T <;> simp [annih, h, mul_add]
  map_smul' c x := by funext T; by_cases h : i ∈ T <;> simp [annih, h, mul_left_comm]

/-- One term `a • annih i + b • create i` as a linear map. -/
def termL (a b : K) (i : Fin n) : (Finset (Fin n) → K) →ₗ[K] (Finset (Fin n) → K) :=
  a • annihL i + b • createL i

/-- `act α β` as a linear map. -/
def actL (α β : Fin n → K) : (Finset (Fin n) → K) →ₗ[K] (Finset (Fin n) → K) := ∑ i, termL (α i) (β i) i

lemma actL_apply (α β : Fin n → K) (ψ : Finset (Fin n) → K) : actL α β ψ = act α β ψ := by
  simp [actL, act, LinearMap.sum_apply, termL, annihL, createL]

lemma termL_anticomm (a b a' b' : K) (i j : Fin n) (ψ : Finset (Fin n) → K) :
    termL a b i (termL a' b' j ψ) + termL a' b' j (termL a b i ψ)
      = if i = j then (a * b' + b * a') • ψ else 0 := by
  have h1 : createL i (createL j ψ) + createL j (createL i ψ) = 0 := create_create i j ψ
  have h2 : annihL i (annihL j ψ) + annihL j (annihL i ψ) = 0 := annih_annih i j ψ
  have h3 : annihL i (createL j ψ) + createL j (annihL i ψ) = if i = j then ψ else 0 := annih_create i j ψ
  have h4 : annihL j (createL i ψ) + createL i (annihL j ψ) = if j = i then ψ else 0 := annih_create j i ψ
  simp only [termL, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  by_cases hij : i = j
  · subst hij
    simp only [if_true] at h3 h4 ⊢
    linear_combination (norm := module) (b * b') • h1 + (a * a') • h2 + (a * b') • h3 + (b * a') • h4
  · simp only [if_neg hij, if_neg (Ne.symm hij)] at h3 h4 ⊢
    linear_combination (norm := module) (b * b') • h1 + (a * a') • h2 + (a * b') • h3 + (b * a') • h4

theorem act_anticomm_pf (α β α' β' : Fin n → K) (ψ : Finset (Fin n) → K) :
    act α β (act α' β' ψ) + act α' β' (act α β ψ) = (∑ i, (α i * β' i + β i * α' i)) • ψ := by
  simp only [← actL_apply]
  have e1 : actL α β (actL α' β' ψ) = ∑ i, ∑ j, termL (α i) (β i) i (termL (α' j) (β' j) j ψ) := by
    simp only [actL, LinearMap.sum_apply, map_sum]
    rw [Finset.sum_comm]
  have e2 : actL α' β' (actL α β ψ) = ∑ i, ∑ j, termL (α' j) (β' j) j (termL (α i) (β i) i ψ) := by
    simp only [actL, LinearMap.sum_apply, map_sum]
  rw [e1, e2, ← Finset.sum_add_distrib, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  simp only [termL_anticomm]
  simp

/-- The split form on the span of the generators. -/
def splitForm (K : Type*) [Field K] (n : ℕ) : LinearMap.BilinForm K ((Fin n → K) × (Fin n → K)) :=
  LinearMap.mk₂ K (fun x y => ∑ i, (x.1 i * y.2 i + x.2 i * y.1 i))
    (fun x x' y => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)
    (fun c x y => by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)
    (fun c x y => by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring)

lemma splitForm_apply (x y : (Fin n → K) × (Fin n → K)) :
    splitForm K n x y = ∑ i, (x.1 i * y.2 i + x.2 i * y.1 i) := rfl

lemma splitForm_symm (x y : (Fin n → K) × (Fin n → K)) : splitForm K n x y = splitForm K n y x := by
  simp only [splitForm_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma splitForm_left_zero (x : (Fin n → K) × (Fin n → K)) (h : ∀ y, splitForm K n x y = 0) : x = 0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have := h (0, Pi.single i 1)
    simpa [splitForm_apply, Pi.single_apply] using this
  · have := h (Pi.single i 1, 0)
    simpa [splitForm_apply, Pi.single_apply] using this

lemma splitForm_nondegenerate : (splitForm K n).Nondegenerate :=
  ⟨splitForm_left_zero, fun x h => splitForm_left_zero x fun y => by rw [splitForm_symm]; exact h y⟩

theorem annihilator_card_le_pf {m : ℕ} (ψ : Finset (Fin n) → K) (hψ : ψ ≠ 0)
    (v : Fin m → (Fin n → K) × (Fin n → K)) (hv : LinearIndependent K v)
    (hann : ∀ k, act (v k).1 (v k).2 ψ = 0) : m ≤ n := by
  have hzero : ∀ α β : Fin n → K, act α β (0 : Finset (Fin n) → K) = 0 := fun α β => by
    rw [← actL_apply, map_zero]
  have hQ : ∀ k l, splitForm K n (v k) (v l) = 0 := fun k l => by
    have h := act_anticomm_pf (v k).1 (v k).2 (v l).1 (v l).2 ψ
    rw [hann k, hann l, hzero, hzero, add_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_right hψ
  set W : Submodule K ((Fin n → K) × (Fin n → K)) := Submodule.span K (Set.range v) with hW
  have hle : W ≤ (splitForm K n).orthogonal W := by
    rw [hW, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    refine LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx => ?_
    show splitForm K n x (v l) = 0
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hQ k l
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
  have hrank : Module.finrank K W = m := by
    rw [hW, finrank_span_eq_card hv, Fintype.card_fin]
  have horth := LinearMap.BilinForm.finrank_orthogonal (splitForm_nondegenerate (K := K) (n := n)) W
  have hV : Module.finrank K ((Fin n → K) × (Fin n → K)) = n + n := by simp
  have hmono := Submodule.finrank_mono hle
  rw [horth, hV, hrank] at hmono
  omega

/-! ### The flat vector -/

theorem flat_isEven_pf : IsEven (flat : Finset (Fin n) → K) := fun T hT => by simp [flat, hT]

/-- The alternating sum of the signs of a set, listed increasingly: `1 - 1 + 1 - …`. -/
lemma sum_sgn (T : Finset (Fin n)) : ∑ j ∈ T, (sgn T j : K) = if Even T.card then 0 else 1 := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a s hs ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hs a h)
    have hsa : (sgn s a : K) = (-1) ^ s.card := by
      unfold sgn; rw [Finset.filter_true_of_mem hs]
    have hrest : ∑ j ∈ s, (sgn (insert a s) j : K) = ∑ j ∈ s, sgn s j :=
      Finset.sum_congr rfl fun j hj => by rw [sgn_insert ha, if_neg (hs j hj).not_gt, one_mul]
    rw [Finset.sum_insert ha, hrest, ih, sgn_insert ha, if_neg (lt_irrefl a), one_mul, hsa,
      Finset.card_insert_of_notMem ha]
    by_cases h : Even s.card
    · simp [h, Nat.even_add_one, h.neg_one_pow]
    · simp [h, Nat.even_add_one, (Nat.not_even_iff_odd.mp h).neg_one_pow]

/-- The same sum over the elements below `k`. -/
lemma sum_sgn_lt (T : Finset (Fin n)) (k : Fin n) :
    ∑ j ∈ T, (if j < k then (sgn T j : K) else 0) = if Even (T.filter (· < k)).card then 0 else 1 := by
  rw [← sum_sgn (K := K) (T.filter (· < k)), ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k := (Finset.mem_filter.mp hj).2
  unfold sgn
  congr 2
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨⟨h.1, h.2.trans hjk⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

lemma tour_eq (k j : Fin n) : (tour k j : K) = 1 - 2 * (if j < k then 1 else 0) - (if j = k then 1 else 0) := by
  unfold tour
  rcases lt_trichotomy k j with h | h | h
  · simp [h, h.not_gt, h.ne']
  · simp [h]
  · simp [h, h.not_gt, h.ne]; ring

/-- The heart of `flat_annih`: the signed sum over a set with an odd number of elements. -/
lemma sum_tour_sgn (T : Finset (Fin n)) (hT : ¬ Even T.card) (k : Fin n) :
    ∑ j ∈ T, (tour k j : K) * sgn T j = if k ∈ T then 0 else sgn T k := by
  have h1 : ∑ j ∈ T, (tour k j : K) * sgn T j
      = ∑ j ∈ T, (sgn T j : K) - 2 * ∑ j ∈ T, (if j < k then (sgn T j : K) else 0)
        - ∑ j ∈ T, (if j = k then (sgn T j : K) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tour_eq]
    split_ifs <;> ring
  rw [h1, sum_sgn, sum_sgn_lt, if_neg hT, Finset.sum_ite_eq' T k]
  have h2 : (1 : K) - 2 * (if Even (T.filter (· < k)).card then 0 else 1) = sgn T k := by
    unfold sgn
    by_cases h : Even (T.filter (· < k)).card
    · rw [if_pos h, h.neg_one_pow]; ring
    · rw [if_neg h, (Nat.not_even_iff_odd.mp h).neg_one_pow]; ring
  rw [h2]
  split_ifs <;> ring

theorem flat_annih_pf (k : Fin n) :
    annih k (flat : Finset (Fin n) → K) = ∑ j, (tour k j : K) • create j (flat : Finset (Fin n) → K) := by
  funext T
  have hR : (∑ j, (tour k j : K) • create j (flat : Finset (Fin n) → K)) T
      = ∑ j ∈ T, (tour k j : K) * (sgn T j * flat (T.erase j)) := by
    simp [Finset.sum_apply, create, mul_ite, Finset.sum_ite_mem]
  rw [hR]
  by_cases hT : Even T.card
  · have hz : ∀ j ∈ T, (tour k j : K) * (sgn T j * flat (T.erase j)) = 0 := fun j hj => by
      have : ¬ Even (T.erase j).card := by
        have h := Finset.card_erase_add_one hj
        rw [← h, Nat.even_add_one] at hT
        exact hT
      simp [flat, this]
    rw [Finset.sum_eq_zero hz]
    by_cases hk : k ∈ T
    · simp [annih, hk]
    · simp [annih, hk, flat, Finset.card_insert_of_notMem hk, Nat.even_add_one, hT]
  · have ho : ∀ j ∈ T, (tour k j : K) * (sgn T j * flat (T.erase j)) = tour k j * sgn T j := fun j hj => by
      have : Even (T.erase j).card := by
        have h := Finset.card_erase_add_one hj
        rw [← h, Nat.even_add_one, not_not] at hT
        exact hT
      simp [flat, this]
    rw [Finset.sum_congr rfl ho, sum_tour_sgn T hT k]
    by_cases hk : k ∈ T
    · simp [annih, hk]
    · simp [annih, hk, flat, Finset.card_insert_of_notMem hk, Nat.even_add_one, hT]

lemma flat_ne_zero : (flat : Finset (Fin n) → K) ≠ 0 := fun h => by
  have := congrFun h ∅
  simp [flat] at this

theorem flat_pure_pf : IsPure (flat : Finset (Fin n) → K) := by
  refine ⟨flat_ne_zero, fun k => (Pi.single k 1, fun j => - tour k j), ?_, fun k => ?_⟩
  · refine LinearIndependent.of_comp (LinearMap.fst K (Fin n → K) (Fin n → K)) ?_
    have h := (Pi.basisFun K (Fin n)).linearIndependent
    convert h using 1
    funext k
    simp
  · simp only [act, Finset.sum_add_distrib, neg_smul, Finset.sum_neg_distrib]
    rw [← flat_annih_pf k]
    simp [Pi.single_apply, ite_smul]

/-! ### Shares -/

/-- Toggle the element `0`. -/
def toggle (T : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) := if 0 ∈ T then T.erase 0 else insert 0 T

lemma toggle_toggle (T : Finset (Fin (n + 1))) : toggle (toggle T) = T := by
  unfold toggle
  by_cases h : (0 : Fin (n + 1)) ∈ T
  · simp [h, Finset.insert_erase h]
  · simp [h]

lemma even_toggle (T : Finset (Fin (n + 1))) : Even (toggle T).card ↔ ¬ Even T.card := by
  unfold toggle
  by_cases h : (0 : Fin (n + 1)) ∈ T
  · rw [if_pos h, ← Finset.card_erase_add_one h, Nat.even_add_one, not_not]
  · rw [if_neg h, Finset.card_insert_of_notMem h, Nat.even_add_one]

theorem card_evens_pf (n : ℕ) : (evens n).card = 2 ^ (n - 1) := by
  rcases n with _ | n
  · decide
  · have h1 : (evens (n + 1)).card
        = (univ.filter (fun T : Finset (Fin (n + 1)) => ¬ Even T.card)).card := by
      refine Finset.card_nbij' toggle toggle ?_ ?_ ?_ ?_
      · intro T hT
        have : Even T.card := by simpa [evens] using hT
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun h => (even_toggle T).mp h this⟩)
      · intro T hT
        have : ¬ Even T.card := by simpa using hT
        simpa [evens, even_toggle] using this
      · intro T _; exact toggle_toggle T
      · intro T _; exact toggle_toggle T
    have h2 : (evens (n + 1)).card
        + (univ.filter (fun T : Finset (Fin (n + 1)) => ¬ Even T.card)).card = 2 ^ (n + 1) := by
      have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin (n + 1)))))
        (fun T => Even T.card)
      simpa [evens] using h
    rw [← h1, pow_succ] at h2
    simp only [Nat.add_sub_cancel]
    omega

section shares
variable {𝕂 : Type*} [RCLike 𝕂]

lemma sum_share (ψ : Finset (Fin n) → 𝕂) (h : ∑ S ∈ evens n, ‖ψ S‖ ^ 2 ≠ 0) : ∑ T ∈ evens n, share ψ T = 1 := by
  unfold share
  rw [← Finset.sum_div, div_self h]

theorem share_sum_pf (ψ : Finset (Fin n) → 𝕂) (hev : IsEven ψ) (h0 : ψ ≠ 0) :
    ∑ T ∈ evens n, share ψ T = 1 := by
  refine sum_share ψ fun h => h0 (funext fun T => ?_)
  by_cases hT : Even T.card
  · have := (Finset.sum_eq_zero_iff_of_nonneg fun S _ => sq_nonneg ‖ψ S‖).mp h T (by simp [evens, hT])
    simpa using this
  · exact hev T hT

lemma evens_nonempty (n : ℕ) : (evens n).Nonempty := ⟨∅, by simp [evens]⟩

theorem exists_share_le_pf (ψ : Finset (Fin n) → 𝕂) : ∃ T ∈ evens n, share ψ T ≤ 1 / 2 ^ (n - 1) := by
  by_cases h : ∑ S ∈ evens n, ‖ψ S‖ ^ 2 = 0
  · exact ⟨∅, by simp [evens], by unfold share; rw [h, div_zero]; positivity⟩
  · refine Finset.exists_le_of_sum_le (evens_nonempty n) ?_
    rw [sum_share ψ h, Finset.sum_const, card_evens_pf, nsmul_eq_mul]
    push_cast
    rw [mul_one_div_cancel (by positivity)]

theorem flat_share_pf (T : Finset (Fin n)) (hT : T ∈ evens n) :
    share (flat : Finset (Fin n) → 𝕂) T = 1 / 2 ^ (n - 1) := by
  have h : ∀ S ∈ evens n, ‖(flat S : 𝕂)‖ ^ 2 = 1 := fun S hS => by
    have : Even S.card := by simpa [evens] using hS
    simp [flat, this]
  unfold share
  rw [h T hT, Finset.sum_congr rfl h, Finset.sum_const, card_evens_pf, nsmul_eq_mul, mul_one]
  push_cast
  rfl

theorem value_pf (n : ℕ) :
    IsGreatest {m : ℝ | ∃ ψ : Finset (Fin n) → 𝕂, IsPure ψ ∧ IsEven ψ ∧ ∀ T ∈ evens n, m ≤ share ψ T}
      (1 / 2 ^ (n - 1)) := by
  refine ⟨⟨flat, flat_pure_pf, flat_isEven_pf, fun T hT => (flat_share_pf T hT).ge⟩, ?_⟩
  rintro m ⟨ψ, -, -, h⟩
  obtain ⟨T, hT, hle⟩ := exists_share_le_pf ψ
  exact (h T hT).trans hle

end shares

end SpinorValue.Proof
