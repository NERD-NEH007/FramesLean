module
public import Frames37.Minors

/-!
The Fourier frame attains 1/49, with 21 low minors and 14 high minors summing to one.
-/

@[expose] public section
namespace Frames37
open Matrix

theorem all_ge : ∀ t ∈ triples, 1/49 ≤ tripleN F t := by
  intro t ht
  rw [minor_value ht]
  split <;> norm_num

theorem minN_eq : minN F = 1 / 49 := by
  apply le_antisymm
  · have ht : ((0,1,2) : Triple) ∈ triples := by decide +kernel
    have hv := minor_value ht
    rw [show cycle ((0,1,2) : Triple) = false by decide +kernel] at hv
    exact (Finset.inf'_le _ ht).trans (le_of_eq hv)
  · exact Finset.le_inf' triples_nonempty _ all_ge

theorem value_classes :
    triples.filter (fun t => tripleN F t = 1/49) = triples.filter (fun t => cycle t = false) ∧
    triples.filter (fun t => tripleN F t = 2/49) = triples.filter (fun t => cycle t = true) := by
  constructor <;> apply Finset.filter_congr <;> intro t ht <;> rw [minor_value ht] <;>
    cases cycle t <;> norm_num

theorem multiplicities :
    (triples.filter (fun t => tripleN F t = 1/49)).card = 21 ∧
    (triples.filter (fun t => tripleN F t = 2/49)).card = 14 := by
  rw [value_classes.1, value_classes.2]
  exact class_counts

theorem sum_eq_one : ∑ t ∈ triples, tripleN F t = 1 := by
  rw [Finset.sum_congr rfl (fun t ht => minor_value ht), Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, Bool.not_eq_true]
  rw [class_counts.1, class_counts.2]
  norm_num

theorem attainment : F * Fᴴ = 1 ∧ minN F = 1/49 := ⟨parseval, minN_eq⟩

end Frames37
