import TwoRowOrder.ProofSup

/-!
The thirteen theorems, restated word for word and proved. Each `example` ties a theorem to its pinned version.
-/
namespace TwoRowOrder.Release
open Matrix

variable {n : ℕ}

theorem bloch_dot_self (f : Fin 2 → ℂ) : bloch f ⬝ᵥ bloch f = energy f ^ 2 :=
  TwoRowOrder.Work.bloch_dot_self_pf f

/-- Every vector of `ℝ ^ 3` is a Bloch vector. -/
theorem bloch_surjective : Function.Surjective bloch :=
  TwoRowOrder.Work.bloch_surjective_pf

theorem mem_parseval_iff (F : Matrix (Fin 2) (Fin n) ℂ) :
    F ∈ parseval ℂ 2 n ↔ ∑ j, energy (column F j) = 2 ∧ ∑ j, bloch (column F j) = 0 :=
  TwoRowOrder.Work.mem_parseval_iff_pf F

theorem minor_eq (F : Matrix (Fin 2) (Fin n) ℂ) (c : Fin 2 ↪o Fin n) :
    minor F c = (energy (column F (c 0)) * energy (column F (c 1)) -
      bloch (column F (c 0)) ⬝ᵥ bloch (column F (c 1))) / 2 :=
  TwoRowOrder.Work.minor_eq_pf F c

/-- In a Parseval frame the squared minors through column `i` sum to its squared length. -/
theorem sum_minors_through (F : Matrix (Fin 2) (Fin n) ℂ) (hF : F ∈ parseval ℂ 2 n) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, ‖F 0 i * F 1 j - F 1 i * F 0 j‖ ^ 2 = energy (column F i) :=
  TwoRowOrder.Work.sum_minors_through_pf F hF i

/-- Caps of angular radii `ρ i ≤ π / 2` around unit vectors `u i` of `ℝ ^ 3` with angular distances at least
`ρ i + ρ j` have total area at most that of the sphere: `∑ 2 π (1 - cos (ρ i)) ≤ 4 π`. -/
theorem cap_packing {ι : Type*} (s : Finset ι) (u : ι → Fin 3 → ℝ) (ρ : ι → ℝ)
    (hu : ∀ i ∈ s, u i ⬝ᵥ u i = 1) (hρ : ∀ i ∈ s, 0 ≤ ρ i ∧ ρ i ≤ Real.pi / 2)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ i + ρ j ≤ Real.arccos (u i ⬝ᵥ u j)) :
    ∑ i ∈ s, (1 - Real.cos (ρ i)) ≤ 2 :=
  TwoRowOrder.Work.cap_packing_pf s u ρ hu hρ hsep

/-- The average bound, from the sum of all squared minors. -/
theorem least_le_average (F : Matrix (Fin 2) (Fin n) ℂ) (hF : F ∈ parseval ℂ 2 n) :
    least F ≤ 2 / ((n : ℝ) * ((n : ℝ) - 1)) :=
  TwoRowOrder.Work.least_le_average_pf F hF

/-- The upper bound. -/
theorem least_le (F : Matrix (Fin 2) (Fin n) ℂ) (hF : F ∈ parseval ℂ 2 n) :
    least F ≤ 16 * ((n : ℝ) - 1) / (n : ℝ) ^ 4 :=
  TwoRowOrder.Work.least_le_pf F hF

/-- The lower bound, with all columns of the same length. -/
theorem exists_frame_ge (hn : 2 ≤ n) :
    ∃ F ∈ parseval ℂ 2 n, (∀ j, energy (column F j) = 2 / (n : ℝ)) ∧ 2 / (n : ℝ) ^ 3 ≤ least F :=
  TwoRowOrder.Work.exists_frame_ge_pf hn

/-- The supremum in `M` is a maximum. -/
theorem M_attained (hn : 2 ≤ n) : ∃ F ∈ parseval ℂ 2 n, least F = M n :=
  TwoRowOrder.Work.M_attained_pf hn

/-- **The order of `M n` is `n⁻³`.** -/
theorem M_bounds (hn : 2 ≤ n) :
    2 / (n : ℝ) ^ 3 ≤ M n ∧ M n ≤ 16 * ((n : ℝ) - 1) / (n : ℝ) ^ 4 :=
  TwoRowOrder.Work.M_bounds_pf hn

/-- The upper bound is an equality at `n = 2`. -/
theorem M_two : M 2 = 1 ∧ 16 * ((2 : ℝ) - 1) / (2 : ℝ) ^ 4 = 1 :=
  TwoRowOrder.Work.M_two_pf

theorem tetraFrame_spec :
    tetraFrame ∈ parseval ℂ 2 4 ∧ ∀ c : Fin 2 ↪o Fin 4, minor tetraFrame c = 1 / 6 :=
  TwoRowOrder.Work.tetraFrame_spec_pf

end TwoRowOrder.Release

example : type_of% @TwoRowOrder.Release.bloch_dot_self = type_of% @TwoRowOrder.bloch_dot_self := rfl
example : type_of% @TwoRowOrder.Release.bloch_surjective = type_of% @TwoRowOrder.bloch_surjective := rfl
example : type_of% @TwoRowOrder.Release.mem_parseval_iff = type_of% @TwoRowOrder.mem_parseval_iff := rfl
example : type_of% @TwoRowOrder.Release.minor_eq = type_of% @TwoRowOrder.minor_eq := rfl
example : type_of% @TwoRowOrder.Release.sum_minors_through = type_of% @TwoRowOrder.sum_minors_through := rfl
universe v in
example : type_of% @TwoRowOrder.Release.cap_packing.{v} = type_of% @TwoRowOrder.cap_packing.{v} := rfl
example : type_of% @TwoRowOrder.Release.least_le_average = type_of% @TwoRowOrder.least_le_average := rfl
example : type_of% @TwoRowOrder.Release.least_le = type_of% @TwoRowOrder.least_le := rfl
example : type_of% @TwoRowOrder.Release.exists_frame_ge = type_of% @TwoRowOrder.exists_frame_ge := rfl
example : type_of% @TwoRowOrder.Release.M_attained = type_of% @TwoRowOrder.M_attained := rfl
example : type_of% @TwoRowOrder.Release.M_bounds = type_of% @TwoRowOrder.M_bounds := rfl
example : type_of% @TwoRowOrder.Release.M_two = type_of% @TwoRowOrder.M_two := rfl
example : type_of% @TwoRowOrder.Release.tetraFrame_spec = type_of% @TwoRowOrder.tetraFrame_spec := rfl
