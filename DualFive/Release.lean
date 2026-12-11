import DualFive.Statement
import FramesCeiling.Ceiling

/-! The complementary three-row frame attains the complex three-by-five optimum
of Theorem 4.1, DOI 10.5281/zenodo.24987005. -/
namespace DualFive
open Matrix FramesCeiling CeilingProof

theorem attained_floor : FeasibleFloor ℂ 3 5 (1/12) := by
  obtain ⟨G,hG,h⟩ := complementary_frame (d := 2) (e := 3) BaseFive.W BaseFive.W_parseval
  refine ⟨G,hG,fun c => ?_⟩
  obtain ⟨s,_,hm⟩ := h c.toEmbedding
  exact (floor_injective (F := BaseFive.W) BaseFive.W_floor s).trans_eq hm.symm

theorem upper {t : ℝ} (ht : FeasibleFloor ℂ 3 5 t) : t ≤ 1/12 := by
  have h := complex_floor_ceiling 3 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) t ht
  norm_num [Nat.choose] at h
  linarith

theorem pointwise (F : Mat 3 5) (hF : F * Fᴴ = 1) :
    minDet F (by decide +kernel) ≤ 1/12 := upper ⟨F,hF,min_le F (by decide +kernel)⟩

/-- The complementary frame of the two-row optimum realizes the three-row objective. -/
theorem attainment : ∃ F : Mat 3 5, F * Fᴴ = 1 ∧ minDet F (by decide +kernel) = 1/12 := by
  obtain ⟨F,hF,h⟩ := attained_floor
  exact ⟨F,hF,le_antisymm (pointwise F hF) (le_min F (by decide +kernel) _ h)⟩

theorem nonempty : (floors ℂ 3 5).Nonempty := ⟨_,attained_floor⟩
theorem bddAbove : BddAbove (floors ℂ 3 5) := ⟨1/12,fun _ ht => upper ht⟩

theorem exact_value : M ℂ 3 5 = (1 : ℝ)/12 :=
  le_antisymm (csSup_le nonempty fun _ ht => upper ht) (le_csSup bddAbove attained_floor)

example : (type_of% @DualFive.attainment) = DualFive.Statement.attainment := rfl
example : (type_of% @DualFive.pointwise) = DualFive.Statement.pointwise := rfl
example : (type_of% @DualFive.upper) = DualFive.Statement.upper := rfl
example : (type_of% @DualFive.attained_floor) = DualFive.Statement.attained_floor := rfl
example : (type_of% @DualFive.nonempty) = DualFive.Statement.nonempty := rfl
example : (type_of% @DualFive.bddAbove) = DualFive.Statement.bddAbove := rfl
example : (type_of% @DualFive.exact_value) = DualFive.Statement.exact_value := rfl

end DualFive
