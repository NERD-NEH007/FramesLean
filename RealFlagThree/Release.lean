import RealFlagThree.Proof

/-!
The nine theorems of `RealFlagThree/Statement.lean`, restated word for word and proved from `RealFlagThree/Proof.lean`.
Each `example` checks that the restated type is the pinned type. The pinned theorems are used only inside `type_of%`.
-/
namespace RealFlagThree.Release
open Matrix

theorem minor_identity (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ orthogonalGroup (Fin 3) ℝ)
    (σ : Equiv.Perm (Fin 3)) :
    (U (σ 0) 0 * U (σ 1) 1 - U (σ 1) 0 * U (σ 0) 1) ^ 2 = U (σ 2) 2 ^ 2 :=
  RealFlagThree.Proof.minorIdentity_proved U hU σ

example : type_of% @RealFlagThree.Release.minor_identity = type_of% @RealFlagThree.minor_identity := rfl

theorem exists_le (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ orthogonalGroup (Fin 3) ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), coord U σ ≤ 1 / 16 :=
  RealFlagThree.Proof.existsLe_proved U hU

example : type_of% @RealFlagThree.Release.exists_le = type_of% @RealFlagThree.exists_le := rfl

theorem witness_mem : witness ∈ orthogonalGroup (Fin 3) ℝ :=
  RealFlagThree.Proof.witnessMem_proved

example : type_of% @RealFlagThree.Release.witness_mem = type_of% @RealFlagThree.witness_mem := rfl

theorem witness_ties :
    (∀ σ : Equiv.Perm (Fin 3), 1 / 16 ≤ coord witness σ) ∧
      {σ : Equiv.Perm (Fin 3) | coord witness σ = 1 / 16} = {tieA, tieB} :=
  RealFlagThree.Proof.witnessTies_proved

example : type_of% @RealFlagThree.Release.witness_ties = type_of% @RealFlagThree.witness_ties := rfl

theorem value :
    IsGreatest {m : ℝ | ∃ U ∈ orthogonalGroup (Fin 3) ℝ, ∀ σ : Equiv.Perm (Fin 3), m ≤ coord U σ} (1 / 16) :=
  RealFlagThree.Proof.value_proved

example : type_of% @RealFlagThree.Release.value = type_of% @RealFlagThree.value := rfl

theorem eq_case (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ orthogonalGroup (Fin 3) ℝ)
    (hmax : ∀ σ : Equiv.Perm (Fin 3), 1 / 16 ≤ coord U σ) :
    ∃ k : Fin 3, U k 0 ^ 2 = 1 / 2 ∧ U k 2 ^ 2 = 1 / 2 ∧
      ∀ i, i ≠ k → U i 0 ^ 2 = 1 / 4 ∧ U i 2 ^ 2 = 1 / 4 :=
  RealFlagThree.Proof.eqCase_proved U hU hmax

example : type_of% @RealFlagThree.Release.eq_case = type_of% @RealFlagThree.eq_case := rfl

theorem max_two_ties (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ orthogonalGroup (Fin 3) ℝ)
    (hmax : ∀ σ : Equiv.Perm (Fin 3), 1 / 16 ≤ coord U σ) :
    {σ : Equiv.Perm (Fin 3) | coord U σ = 1 / 16}.ncard = 2 :=
  RealFlagThree.Proof.maxTwoTies_proved U hU hmax

example : type_of% @RealFlagThree.Release.max_two_ties = type_of% @RealFlagThree.max_two_ties := rfl

theorem gapPoint_mem :
    gapPoint ∈ orthogonalGroup (Fin 3) ℝ ∧ coord gapPoint tieA * coord gapPoint tieB = 1 / 16 :=
  RealFlagThree.Proof.gapPointMem_proved

example : type_of% @RealFlagThree.Release.gapPoint_mem = type_of% @RealFlagThree.gapPoint_mem := rfl

theorem tie_product :
    IsGreatest {p : ℝ | ∃ U ∈ orthogonalGroup (Fin 3) ℝ, p = coord U tieA * coord U tieB} (1 / 16) :=
  RealFlagThree.Proof.tieProduct_proved

example : type_of% @RealFlagThree.Release.tie_product = type_of% @RealFlagThree.tie_product := rfl

end RealFlagThree.Release
