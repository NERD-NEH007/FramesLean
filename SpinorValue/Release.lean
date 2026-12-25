import SpinorValue.Proof

/-!
The twelve theorems of `SpinorValue/Statement.lean`, restated word for word and proved from `SpinorValue/Proof.lean`.
Each one is tied to its pinned version by an equality of types proved by `rfl`.
-/
namespace SpinorValue.Release
open Finset

variable {K : Type*} [Field K] {n : ℕ}

/-! ### 1: the operators -/

/-- The canonical anticommutation relations. -/
theorem car (i j : Fin n) (ψ : Finset (Fin n) → K) :
    create i (create j ψ) + create j (create i ψ) = 0 ∧
      annih i (annih j ψ) + annih j (annih i ψ) = 0 ∧
      annih i (create j ψ) + create j (annih i ψ) = if i = j then ψ else 0 :=
  SpinorValue.Proof.car_pf i j ψ

/-- `annih i` is the transpose of `create i` for the bilinear form `∑ T, φ T * ψ T`. -/
theorem adjoint (i : Fin n) (φ ψ : Finset (Fin n) → K) :
    ∑ T, φ T * annih i ψ T = ∑ T, create i φ T * ψ T :=
  SpinorValue.Proof.adjoint_pf i φ ψ

/-- Two elements of the span anticommute to the split quadratic form times the identity. -/
theorem act_anticomm (α β α' β' : Fin n → K) (ψ : Finset (Fin n) → K) :
    act α β (act α' β' ψ) + act α' β' (act α β ψ) = (∑ i, (α i * β' i + β i * α' i)) • ψ :=
  SpinorValue.Proof.act_anticomm_pf α β α' β' ψ

/-- A nonzero spinor has at most `n` linearly independent annihilators in the span of the generators. -/
theorem annihilator_card_le {m : ℕ} (ψ : Finset (Fin n) → K) (hψ : ψ ≠ 0)
    (v : Fin m → (Fin n → K) × (Fin n → K)) (hv : LinearIndependent K v)
    (hann : ∀ k, act (v k).1 (v k).2 ψ = 0) : m ≤ n :=
  SpinorValue.Proof.annihilator_card_le_pf ψ hψ v hv hann

/-! ### 2: the flat pure spinor -/

theorem flat_isEven : IsEven (flat : Finset (Fin n) → K) :=
  SpinorValue.Proof.flat_isEven_pf

/-- The key identity: `annih k flat = ∑ j, tour k j • create j flat`. -/
theorem flat_annih (k : Fin n) :
    annih k (flat : Finset (Fin n) → K) = ∑ j, (tour k j : K) • create j (flat : Finset (Fin n) → K) :=
  SpinorValue.Proof.flat_annih_pf k

theorem flat_pure : IsPure (flat : Finset (Fin n) → K) :=
  SpinorValue.Proof.flat_pure_pf

/-! ### 3: shares -/

theorem card_evens (n : ℕ) : (evens n).card = 2 ^ (n - 1) :=
  SpinorValue.Proof.card_evens_pf n

theorem share_sum {𝕂 : Type*} [RCLike 𝕂] (ψ : Finset (Fin n) → 𝕂) (hev : IsEven ψ) (h0 : ψ ≠ 0) :
    ∑ T ∈ evens n, share ψ T = 1 :=
  SpinorValue.Proof.share_sum_pf ψ hev h0

/-- The trivial bound. It needs no hypothesis: if the even part is zero, every share is `0`. -/
theorem exists_share_le {𝕂 : Type*} [RCLike 𝕂] (ψ : Finset (Fin n) → 𝕂) :
    ∃ T ∈ evens n, share ψ T ≤ 1 / 2 ^ (n - 1) :=
  SpinorValue.Proof.exists_share_le_pf ψ

theorem flat_share {𝕂 : Type*} [RCLike 𝕂] (T : Finset (Fin n)) (hT : T ∈ evens n) :
    share (flat : Finset (Fin n) → 𝕂) T = 1 / 2 ^ (n - 1) :=
  SpinorValue.Proof.flat_share_pf T hT

/-! ### 4: the value -/

/-- The largest least share over the even pure spinors is `1 / 2 ^ (n - 1)`, attained by `flat`. -/
theorem value {𝕂 : Type*} [RCLike 𝕂] (n : ℕ) :
    IsGreatest {m : ℝ | ∃ ψ : Finset (Fin n) → 𝕂, IsPure ψ ∧ IsEven ψ ∧ ∀ T ∈ evens n, m ≤ share ψ T}
      (1 / 2 ^ (n - 1)) :=
  SpinorValue.Proof.value_pf n

end SpinorValue.Release

/-! ### Ties to the pinned statements

The universe is named on both sides: without it Lean gives the two sides different universe parameters and `rfl` fails.
-/

universe u

example : type_of% @SpinorValue.Release.car.{u} = type_of% @SpinorValue.car.{u} := rfl
example : type_of% @SpinorValue.Release.adjoint.{u} = type_of% @SpinorValue.adjoint.{u} := rfl
example : type_of% @SpinorValue.Release.act_anticomm.{u} = type_of% @SpinorValue.act_anticomm.{u} := rfl
example : type_of% @SpinorValue.Release.annihilator_card_le.{u} = type_of% @SpinorValue.annihilator_card_le.{u} := rfl
example : type_of% @SpinorValue.Release.flat_isEven.{u} = type_of% @SpinorValue.flat_isEven.{u} := rfl
example : type_of% @SpinorValue.Release.flat_annih.{u} = type_of% @SpinorValue.flat_annih.{u} := rfl
example : type_of% @SpinorValue.Release.flat_pure.{u} = type_of% @SpinorValue.flat_pure.{u} := rfl
example : type_of% @SpinorValue.Release.card_evens = type_of% @SpinorValue.card_evens := rfl
example : type_of% @SpinorValue.Release.share_sum.{u} = type_of% @SpinorValue.share_sum.{u} := rfl
example : type_of% @SpinorValue.Release.exists_share_le.{u} = type_of% @SpinorValue.exists_share_le.{u} := rfl
example : type_of% @SpinorValue.Release.flat_share.{u} = type_of% @SpinorValue.flat_share.{u} := rfl
example : type_of% @SpinorValue.Release.value.{u} = type_of% @SpinorValue.value.{u} := rfl

/-! ### Axioms -/

#print axioms SpinorValue.Release.car
#print axioms SpinorValue.Release.adjoint
#print axioms SpinorValue.Release.act_anticomm
#print axioms SpinorValue.Release.annihilator_card_le
#print axioms SpinorValue.Release.flat_isEven
#print axioms SpinorValue.Release.flat_annih
#print axioms SpinorValue.Release.flat_pure
#print axioms SpinorValue.Release.card_evens
#print axioms SpinorValue.Release.share_sum
#print axioms SpinorValue.Release.exists_share_le
#print axioms SpinorValue.Release.flat_share
#print axioms SpinorValue.Release.value
