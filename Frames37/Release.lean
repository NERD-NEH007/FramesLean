module
public import Frames37.Optimum
public import Frames37.ETF

/-!
# Seven-column Fourier attainment

Release interface for the attainment result, in the conventions of Frames36.
The supremum inequality is a corollary of the explicit witness.
-/
public section
namespace Frames37.Release
open Matrix

/-- The Fourier frame is Parseval and its minimum squared minor equals 1/49. -/
theorem attainment : F * Fᴴ = 1 ∧ minN F = 1 / 49 := Frames37.attainment

theorem F_parseval : F * Fᴴ = 1 := attainment.1

theorem F_ge : ∀ t ∈ triples, (1 : ℝ) / 49 ≤ N F t.1 t.2.1 t.2.2 := Frames37.all_ge

theorem F_sum : S F = 1 := Frames37.sum_eq_one

theorem MC37_bddAbove : BddAbove achievedMinima := Frames37.MC37_bddAbove

/-- The set of attained minimum values is nonempty: the Fourier frame is a witness. -/
theorem MC37_nonempty : achievedMinima.Nonempty := Frames37.MC37_nonempty

/-- Only the lower bound is established. The matching upper bound is open. -/
theorem MC37_lower : (1 : ℝ) / 49 ≤ MC37 := Frames37.MC37_lower

example : (type_of% @attainment) = Statement.Attainment := rfl
example : (type_of% @F_parseval) = Statement.Parseval := rfl
example : (type_of% @F_ge) = Statement.AllGE := rfl
example : (type_of% @F_sum) = Statement.SumOne := rfl
example : (type_of% @MC37_bddAbove) = Statement.Bounded := rfl
example : (type_of% @MC37_lower) = Statement.LowerBound := rfl
example : (type_of% @F_ge) = (type_of% @Frames37.all_ge) := rfl
example : (type_of% @F_sum) = (type_of% @Frames37.sum_eq_one) := rfl
example : (type_of% @MC37_nonempty) = (type_of% @Frames37.MC37_nonempty) := rfl

end Frames37.Release
