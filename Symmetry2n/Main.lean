/-
Theorem A: the headline statements of `Statement.lean`, proved.
-/
module

public import Symmetry2n.Classification

@[expose] public section

namespace Symmetry2n

open Matrix

local notation "O3" => orthogonalGroup (Fin 3) ℝ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

variable {n : ℕ}

lemma optHyp_of_maxData (hn : 3 ≤ n) {F : Matrix (Fin 2) (Fin n) ℂ} (D : MaxData n F) :
    OptHyp n (fw F) (fu F) (minMinorSq F) :=
  ⟨hn, D.hm, D.ha, D.hu, D.hinj, D.hsum, D.hcen, D.hrd, D.hopt⟩

lemma orderOf_pos_of_mem (hn : 3 ≤ n) {F : Matrix (Fin 2) (Fin n) ℂ} (D : MaxData n F)
    {A : O3} (hA : A ∈ symmetrySet F) : 0 < orderOf A := by
  haveI := finite_symSubgroup hn D
  have h := orderOf_pos (⟨A, hA⟩ : symSubgroup F)
  rwa [← orderOf_submonoid (H := (symSubgroup F).toSubmonoid)] at h

/-- **Theorem A (rotation orders).** -/
theorem theoremA_noLargeRotation : TheoremA_NoLargeRotation := by
  intro n hn F hF A hA hdet
  have D := maxData_of_maximizer (by omega) hF
  have hpos := orderOf_pos_of_mem hn D hA
  exact ⟨hpos, (optHyp_of_maxData hn D).orderOf_lt_twelve A hdet (perm_of_mem D.hcol hA) hpos⟩

/-- The rotation subgroup `G ∩ SO(3)`. -/
def rotSubgroup (F : Matrix (Fin 2) (Fin n) ℂ) : Subgroup O3 where
  carrier := {A | A ∈ symmetrySet F ∧ (A : M3).det = 1}
  one_mem' := ⟨(symSubgroup F).one_mem, by simp⟩
  mul_mem' := by
    rintro A B ⟨hA, dA⟩ ⟨hB, dB⟩
    exact ⟨(symSubgroup F).mul_mem hA hB, by simp [det_mul, dA, dB]⟩
  inv_mem' := by
    rintro A ⟨hA, dA⟩
    refine ⟨(symSubgroup F).inv_mem hA, ?_⟩
    have h : ((A⁻¹ : O3) : M3).det * (A : M3).det = 1 := by
      rw [← det_mul, ← UnitaryGroup.mul_val, inv_mul_cancel, UnitaryGroup.one_val, det_one]
    rw [dA, mul_one] at h; exact h

lemma card_sym_le_two_mul (F : Matrix (Fin 2) (Fin n) ℂ) [Finite (symSubgroup F)] :
    Nat.card (symSubgroup F) ≤ 2 * Nat.card (rotSubgroup F) := by
  classical
  haveI : Finite (rotSubgroup F) := by
    apply Finite.of_injective (fun A : rotSubgroup F => (⟨A, A.2.1⟩ : symSubgroup F))
    intro A B h; exact Subtype.ext (Subtype.mk.inj h)
  by_cases hex : ∃ B ∈ symmetrySet F, (B : M3).det = -1
  · obtain ⟨B, hB, dB⟩ := hex
    let f : symSubgroup F → rotSubgroup F ⊕ rotSubgroup F := fun A =>
      if h : ((A : O3) : M3).det = 1 then Sum.inl ⟨A, A.2, h⟩
      else Sum.inr ⟨B⁻¹ * A, (symSubgroup F).mul_mem ((symSubgroup F).inv_mem hB) A.2, by
        have hA : ((A : O3) : M3).det = -1 := (det_orth (A : O3)).resolve_left h
        have h1 : ((B⁻¹ : O3) : M3).det * (B : M3).det = 1 := by
          rw [← det_mul, ← UnitaryGroup.mul_val, inv_mul_cancel, UnitaryGroup.one_val, det_one]
        rw [dB] at h1
        simp only [UnitaryGroup.mul_val, det_mul, hA]; linarith⟩
    have hf : Function.Injective f := by
      intro A A' h
      simp only [f] at h
      by_cases h1 : ((A : O3) : M3).det = 1 <;> by_cases h2 : ((A' : O3) : M3).det = 1
      · rw [dif_pos h1, dif_pos h2] at h
        exact Subtype.ext (Subtype.mk.inj (Sum.inl_injective h))
      · rw [dif_pos h1, dif_neg h2] at h; exact absurd h Sum.inl_ne_inr
      · rw [dif_neg h1, dif_pos h2] at h; exact absurd h Sum.inr_ne_inl
      · rw [dif_neg h1, dif_neg h2] at h
        exact Subtype.ext (mul_left_cancel (Subtype.mk.inj (Sum.inr_injective h)))
    have := Nat.card_le_card_of_injective f hf
    rw [Nat.card_sum] at this; omega
  · push_neg at hex
    have hf : Function.Injective (fun A : symSubgroup F => (⟨A, A.2,
        (det_orth (A : O3)).resolve_right (hex A A.2)⟩ : rotSubgroup F)) := by
      intro A B h; exact Subtype.ext (Subtype.mk.inj h)
    have := Nat.card_le_card_of_injective _ hf
    omega

lemma card_sym_le (hn : 3 ≤ n) {F : Matrix (Fin 2) (Fin n) ℂ} (hF : IsMaximizer F) :
    Finite (symSubgroup F) ∧ Nat.card (symSubgroup F) ≤ 120 := by
  have D := maxData_of_maximizer (by omega) hF
  haveI := finite_symSubgroup hn D
  haveI : Finite (rotSubgroup F) := by
    apply Finite.of_injective (fun A : rotSubgroup F => (⟨A, A.2.1⟩ : symSubgroup F))
    intro A B h; exact Subtype.ext (Subtype.mk.inj h)
  have h60 : Nat.card (rotSubgroup F) ≤ 60 := by
    apply card_le_sixty (H := rotSubgroup F) (fun A hA => hA.2)
    intro A hA
    exact (theoremA_noLargeRotation n hn F hF A hA.1 hA.2).2
  exact ⟨inferInstance, by have := card_sym_le_two_mul F; omega⟩

/-- **Theorem A (group bound).** -/
theorem theoremA_groupBound : TheoremA_GroupBound := by
  intro n hn F hF
  obtain ⟨hfin, hcard⟩ := card_sym_le hn hF
  haveI : Finite (symmetrySet F) := hfin
  have : (symmetrySet F).encard = (Nat.card (symSubgroup F) : ℕ∞) := by
    rw [Set.encard, ENat.card_eq_coe_natCard]
    rfl
  rw [this]
  exact_mod_cast hcard

/-- The orbit of a direction. -/
def orbOf (F : Matrix (Fin 2) (Fin n) ℂ) (x : V3) : Set V3 :=
  {y | ∃ A ∈ symmetrySet F, y = (A : M3) *ᵥ x}

/-- **Theorem A (orbit count).** -/
theorem theoremA_orbitBound : TheoremA_OrbitBound := by
  classical
  intro n hn F hF
  have D := maxData_of_maximizer (by omega) hF
  obtain ⟨hfin, hcard⟩ := card_sym_le hn hF
  have hsite : siteOrbits F = Set.range (fun i => orbOf F (fu F i)) := by
    ext O; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [blochSet_eq_range D.hcol] at hx
      obtain ⟨i, rfl⟩ := hx
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨fu F i, by rw [blochSet_eq_range D.hcol]; exact ⟨i, rfl⟩, rfl⟩
  have hfinS : (siteOrbits F).Finite := by rw [hsite]; exact Set.finite_range _
  -- each orbit has at most `120` elements
  have horb : ∀ x, (orbOf F x).ncard ≤ 120 := by
    intro x
    have : orbOf F x = (fun A : symSubgroup F => ((A : O3) : M3) *ᵥ x) '' Set.univ := by
      ext y; constructor
      · rintro ⟨A, hA, rfl⟩; exact ⟨⟨A, hA⟩, trivial, rfl⟩
      · rintro ⟨A, -, rfl⟩; exact ⟨A, A.2, rfl⟩
    rw [this]
    calc _ ≤ (Set.univ : Set (symSubgroup F)).ncard := Set.ncard_image_le Set.finite_univ
      _ = Nat.card (symSubgroup F) := Set.ncard_univ _
      _ ≤ 120 := hcard
  set r := (siteOrbits F).ncard
  have hupper : r ≤ n := by
    simp only [r]
    rw [hsite, ← Set.image_univ]
    calc _ ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_image_le Set.finite_univ
      _ = n := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  -- `n ≤ 120 r` by counting fibres of `i ↦ orbit of site i`
  have hlower : n ≤ 120 * r := by
    let f : Fin n → Set V3 := fun i => orbOf F (fu F i)
    let T := hfinS.toFinset
    have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), f i ∈ T := by
      intro i _; rw [Set.Finite.mem_toFinset, hsite]; exact ⟨i, rfl⟩
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    have hT : T.card = r := (Set.ncard_eq_toFinset_card _ hfinS).symm
    have hle : ∀ O ∈ T, (Finset.univ.filter fun i => f i = O).card ≤ 120 := by
      intro O hO
      rw [Set.Finite.mem_toFinset, hsite] at hO
      obtain ⟨i0, rfl⟩ := hO
      have hOfin : (orbOf F (fu F i0)).Finite := by
        have : (orbOf F (fu F i0)).ncard ≤ 120 := horb _
        by_contra hinf
        have : (orbOf F (fu F i0)) = (fun A : symSubgroup F => ((A : O3) : M3) *ᵥ fu F i0) ''
            Set.univ := by
          ext y; constructor
          · rintro ⟨A, hA, rfl⟩; exact ⟨⟨A, hA⟩, trivial, rfl⟩
          · rintro ⟨A, -, rfl⟩; exact ⟨A, A.2, rfl⟩
        exact hinf (this ▸ Set.Finite.image _ Set.finite_univ)
      calc (Finset.univ.filter fun i => f i = orbOf F (fu F i0)).card
          ≤ hOfin.toFinset.card := by
            apply Finset.card_le_card_of_injOn (fun i => fu F i)
            · intro i hi
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
              rw [Finset.mem_coe, Set.Finite.mem_toFinset, ← hi]
              exact ⟨1, (symSubgroup F).one_mem, by simp⟩
            · intro i _ j _ h; exact D.hinj h
        _ = (orbOf F (fu F i0)).ncard := (Set.ncard_eq_toFinset_card _ hOfin).symm
        _ ≤ 120 := horb _
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ = ∑ O ∈ T, (Finset.univ.filter fun i => f i = O).card := hfib
      _ ≤ ∑ _O ∈ T, 120 := Finset.sum_le_sum hle
      _ = 120 * r := by rw [Finset.sum_const, hT, smul_eq_mul, mul_comm]
  refine ⟨?_, hupper⟩
  rw [Nat.ceil_le, div_le_iff₀ (by norm_num)]
  exact_mod_cast (by omega : n ≤ r * 120)

end Symmetry2n
