import SpinorValue.Release
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
Checks that must be able to fail: each altered statement is proved false, and the hypotheses of `share_sum` are shown
to be satisfiable.
-/
namespace SpinorValue.Controls
open Finset

/-! ### Purity bites -/

/-- `e_∅ + e_{0123}`. -/
def two : Finset (Fin 4) → ℚ := Pi.single ∅ 1 + Pi.single Finset.univ 1

theorem two_isEven : IsEven two := by
  intro T hT
  have h1 : T ≠ ∅ := by rintro rfl; exact hT (by decide)
  have h2 : T ≠ Finset.univ := by rintro rfl; exact hT (by decide)
  simp [two, h1, h2]

lemma two_annihilator (α β : Fin 4 → ℚ) (h : act α β two = 0) : α = 0 ∧ β = 0 := by
  have ev : ∀ T : Finset (Fin 4), ∑ i, (α i * annih i two T + β i * create i two T) = 0 := fun T => by
    have := congrFun h T
    simpa [act, Finset.sum_apply] using this
  have hβ : ∀ i, β i = 0 := by
    intro i
    have hc : ∀ i j : Fin 4, annih j two {i} = 0 := by decide +kernel
    have hd : ∀ i j : Fin 4, create j two {i} = if j = i then 1 else 0 := by decide +kernel
    have := ev {i}
    simpa [hc, hd] using this
  have hα : ∀ i, α i = 0 := by
    intro i
    have hc : ∀ i j : Fin 4, j ≠ i → annih j two (Finset.univ.erase i) = 0 := by decide +kernel
    have hd : ∀ i : Fin 4, annih i two (Finset.univ.erase i) ≠ 0 := fun i => by
      have he : (Pi.single ∅ 1 : Finset (Fin 4) → ℚ) Finset.univ = 0 := Pi.single_eq_of_ne (by decide) _
      have hu : two Finset.univ = 1 := by simp [two, he]
      simp [annih, sgn, Finset.insert_erase, hu]
    have h1 := ev (Finset.univ.erase i)
    simp only [hβ, zero_mul, add_zero] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hc i j hj, mul_zero]) (by simp)] at h1
    exact (mul_eq_zero.mp h1).resolve_right (hd i)
  exact ⟨funext hα, funext hβ⟩

theorem two_not_isPure : ¬ IsPure two := by
  rintro ⟨-, v, hv, h⟩
  obtain ⟨h1, h2⟩ := two_annihilator _ _ (h 0)
  exact hv.ne_zero 0 (Prod.ext h1 h2)

/-- The control as asked: an even vector that is not pure. -/
theorem purity_bites :
    IsEven (Pi.single ∅ 1 + Pi.single Finset.univ 1 : Finset (Fin 4) → ℚ) ∧
      ¬ IsPure (Pi.single ∅ 1 + Pi.single Finset.univ 1 : Finset (Fin 4) → ℚ) :=
  ⟨two_isEven, two_not_isPure⟩

/-! ### `annihilator_card_le` needs `ψ ≠ 0` -/

theorem annihilator_card_le_needs_ne_zero :
    ¬ ∀ {n m : ℕ} (ψ : Finset (Fin n) → ℚ) (v : Fin m → (Fin n → ℚ) × (Fin n → ℚ)),
      LinearIndependent ℚ v → (∀ k, act (v k).1 (v k).2 ψ = 0) → m ≤ n := by
  intro H
  have hli : LinearIndependent ℚ
      (![(fun _ => 1, fun _ => 0), (fun _ => 0, fun _ => 1)] : Fin 2 → (Fin 1 → ℚ) × (Fin 1 → ℚ)) := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 := congrFun (congrArg Prod.fst h) 0
    have h2 := congrFun (congrArg Prod.snd h) 0
    simp at h1 h2
    exact ⟨h1, h2⟩
  have := H (n := 1) (m := 2) 0 _ hli fun k => by
    funext T
    simp [act, annih, create, Finset.sum_apply]
  omega

/-! ### `flat_annih` with the opposite sign -/

theorem flat_annih_opposite_sign :
    annih (0 : Fin 2) (flat : Finset (Fin 2) → ℚ) ≠
      ∑ j, (-(tour (0 : Fin 2) j : ℚ)) • create j (flat : Finset (Fin 2) → ℚ) := by
  intro h
  have h1 := congrFun h {1}
  revert h1
  decide +kernel

/-! ### `card_evens` off by one -/

theorem card_evens_off_by_one : (evens 3).card ≠ 8 := by decide

/-! ### `value` with `1 / 2 ^ n` -/

theorem value_off_by_one :
    ¬ IsGreatest {m : ℝ | ∃ ψ : Finset (Fin 1) → ℝ, IsPure ψ ∧ IsEven ψ ∧ ∀ T ∈ evens 1, m ≤ share ψ T}
      (1 / 2 ^ 1) := by
  intro h
  have := h.unique (SpinorValue.Release.value (𝕂 := ℝ) 1)
  norm_num at this

/-! ### `share_sum` needs `ψ ≠ 0` -/

theorem share_sum_needs_ne_zero :
    ¬ ∀ {n : ℕ} (ψ : Finset (Fin n) → ℝ), IsEven ψ → ∑ T ∈ evens n, share ψ T = 1 := by
  intro H
  have := H (n := 0) 0 fun _ _ => rfl
  simp [share] at this

/-- For `ψ = 0` the sum of the shares is `0`, for every `n`. -/
theorem share_sum_zero (n : ℕ) : ∑ T ∈ evens n, share (0 : Finset (Fin n) → ℝ) T = 0 := by
  simp [share]

/-- `share_sum` also needs evenness: a nonzero vector supported on an odd subset has share sum `0`. -/
theorem share_sum_needs_isEven :
    ¬ ∀ {n : ℕ} (ψ : Finset (Fin n) → ℝ), ψ ≠ 0 → ∑ T ∈ evens n, share ψ T = 1 := by
  intro H
  have h0 : (Pi.single {0} 1 : Finset (Fin 1) → ℝ) ≠ 0 := fun h => by
    have := congrFun h {0}
    simp at this
  have h1 := H _ h0
  have h2 : ∀ T ∈ evens 1, (Pi.single {0} 1 : Finset (Fin 1) → ℝ) T = 0 := fun T hT => by
    refine Pi.single_eq_of_ne ?_ _
    rintro rfl
    exact absurd hT (by decide)
  rw [Finset.sum_eq_zero fun T hT => by simp [share, h2 T hT]] at h1
  exact zero_ne_one h1

/-! ### The hypotheses of `share_sum` are satisfiable -/

theorem share_sum_hypotheses_satisfiable :
    IsEven (flat : Finset (Fin 3) → ℝ) ∧ (flat : Finset (Fin 3) → ℝ) ≠ 0 ∧
      ∑ T ∈ evens 3, share (flat : Finset (Fin 3) → ℝ) T = 1 :=
  have h : IsEven (flat : Finset (Fin 3) → ℝ) := SpinorValue.Release.flat_isEven
  have h0 : (flat : Finset (Fin 3) → ℝ) ≠ 0 := SpinorValue.Release.flat_pure.1
  ⟨h, h0, SpinorValue.Release.share_sum _ h h0⟩

end SpinorValue.Controls

#print axioms SpinorValue.Controls.purity_bites
#print axioms SpinorValue.Controls.annihilator_card_le_needs_ne_zero
#print axioms SpinorValue.Controls.flat_annih_opposite_sign
#print axioms SpinorValue.Controls.card_evens_off_by_one
#print axioms SpinorValue.Controls.value_off_by_one
#print axioms SpinorValue.Controls.share_sum_needs_ne_zero
#print axioms SpinorValue.Controls.share_sum_zero
#print axioms SpinorValue.Controls.share_sum_needs_isEven
#print axioms SpinorValue.Controls.share_sum_hypotheses_satisfiable
