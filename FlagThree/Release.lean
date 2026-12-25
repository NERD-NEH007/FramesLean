import FlagThree.Proof

/-!
The nine theorems of `FlagThree/Statement.lean`, restated word for word and proved from `FlagThree/Proof.lean`.
-/
namespace FlagThree.Release
open Matrix

/-! ### 1: the reduction -/

/-- The complementary-minor identity for unitary matrices. -/
theorem minor_identity (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (σ : Equiv.Perm (Fin 3)) : p2 U (σ 0) (σ 1) = Complex.normSq (U (σ 2) 2) :=
  FlagThreeProof.minor_identity_proof U hU σ

/-- Phases on the rows and on the columns change no coordinate. -/
theorem torus_invariant (U : Matrix (Fin 3) (Fin 3) ℂ) (d e : Fin 3 → ℂ) (hd : ∀ i, ‖d i‖ = 1)
    (he : ∀ j, ‖e j‖ = 1) (σ : Equiv.Perm (Fin 3)) :
    coord (Matrix.of fun i j => d i * U i j * e j) σ = coord U σ :=
  FlagThreeProof.torus_invariant_proof U d e hd he σ

/-! ### 2: the bound and the value -/

theorem exists_le (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ unitaryGroup (Fin 3) ℂ) :
    ∃ σ : Equiv.Perm (Fin 3), coord U σ ≤ 1 / 9 :=
  FlagThreeProof.exists_le_proof U hU

theorem fourier_mem : fourierMat ∈ unitaryGroup (Fin 3) ℂ :=
  FlagThreeProof.fourier_mem_proof

theorem fourier_coord (σ : Equiv.Perm (Fin 3)) : coord fourierMat σ = 1 / 9 :=
  FlagThreeProof.fourier_coord_proof σ

theorem conj_fourier (σ : Equiv.Perm (Fin 3)) :
    fourierMat.map (starRingEnd ℂ) ∈ unitaryGroup (Fin 3) ℂ ∧ coord (fourierMat.map (starRingEnd ℂ)) σ = 1 / 9 :=
  FlagThreeProof.conj_fourier_proof σ

/-- The largest least coordinate over the unitary group is `1 / 9`. -/
theorem value :
    IsGreatest {m : ℝ | ∃ U ∈ unitaryGroup (Fin 3) ℂ, ∀ σ : Equiv.Perm (Fin 3), m ≤ coord U σ} (1 / 9) :=
  FlagThreeProof.value_proof

/-! ### 3: the maximizers -/

/-- At a maximizer the first and the last column are flat. -/
theorem flat_of_max (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (hmax : ∀ σ : Equiv.Perm (Fin 3), 1 / 9 ≤ coord U σ) :
    ∀ i, Complex.normSq (U i 0) = 1 / 3 ∧ Complex.normSq (U i 2) = 1 / 3 :=
  FlagThreeProof.flat_of_max_proof U hU hmax

/-- At a maximizer the phase vector is a rotation of `(1, om, om ^ 2)` or of `(1, om ^ 2, om)`. -/
theorem phases_of_max (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (hmax : ∀ σ : Equiv.Perm (Fin 3), 1 / 9 ≤ coord U σ) :
    ‖phase U 0‖ = 1 ∧
      ((phase U 1 = phase U 0 * om ∧ phase U 2 = phase U 0 * om ^ 2) ∨
        (phase U 1 = phase U 0 * om ^ 2 ∧ phase U 2 = phase U 0 * om)) :=
  FlagThreeProof.phases_of_max_proof U hU hmax

/-! ### Ties to the pinned statements -/

example : type_of% @FlagThree.Release.minor_identity = type_of% @FlagThree.minor_identity := rfl
example : type_of% @FlagThree.Release.torus_invariant = type_of% @FlagThree.torus_invariant := rfl
example : type_of% @FlagThree.Release.exists_le = type_of% @FlagThree.exists_le := rfl
example : type_of% @FlagThree.Release.fourier_mem = type_of% @FlagThree.fourier_mem := rfl
example : type_of% @FlagThree.Release.fourier_coord = type_of% @FlagThree.fourier_coord := rfl
example : type_of% @FlagThree.Release.conj_fourier = type_of% @FlagThree.conj_fourier := rfl
example : type_of% @FlagThree.Release.value = type_of% @FlagThree.value := rfl
example : type_of% @FlagThree.Release.flat_of_max = type_of% @FlagThree.flat_of_max := rfl
example : type_of% @FlagThree.Release.phases_of_max = type_of% @FlagThree.phases_of_max := rfl

end FlagThree.Release
