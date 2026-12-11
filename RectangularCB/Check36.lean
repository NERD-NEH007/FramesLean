import RectangularCB.Complex
import RectangularCB.Statement
import Frames36.Statement
import Mathlib.Tactic.FinCases

/-!
Specializing the rectangular identity to the increasing triples of Frames36 gives the pinned three-by-six formula.
-/

namespace RectangularCB
open Matrix

private def tripleOf (s : ColSet 3 (Fin 6)) : Fin 6 × Fin 6 × Fin 6 :=
  (cols s 0, cols s 1, cols s 2)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- The released 3-by-6 identity, specialized from the rectangular theorem. -/
theorem cauchyBinet36 (G : Matrix (Fin 3) (Fin 6) ℂ) :
    ((Frames36.S G : ℝ) : ℂ) = (G * Gᴴ).det := by
  rw [← sum_normSq]
  congr 1
  unfold Frames36.S
  have hinj : Function.Injective tripleOf := by
    intro s t h
    have he : (⇑(cols s) : Fin 3 → Fin 6) = cols t := by
      funext i
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg (fun x => x.2.1) h
      · exact congrArg (fun x => x.2.2) h
    apply Subtype.ext
    simpa only [cols, Finset.image_orderEmbOfFin_univ] using congrArg (Finset.image · Finset.univ) he
  have him : Finset.univ.image tripleOf = Frames36.triples := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (cols s).strictMono (by decide +kernel : (0 : Fin 3) < 1),
        (cols s).strictMono (by decide +kernel : (1 : Fin 3) < 2)⟩
    · rw [Finset.card_image_of_injective _ hinj]
      decide +kernel
  rw [← him, Finset.sum_image (fun a _ b _ h => hinj h)]
  apply Finset.sum_congr rfl
  intro s _
  have hc : ![cols s 0, cols s 1, cols s 2] = ⇑(cols s) := by
    funext i
    fin_cases i <;> rfl
  unfold Frames36.N Frames36.minor tripleOf
  rw [hc]

section
variable (k : ℕ) (α R : Type*) [Fintype α] [LinearOrder α] [CommRing R]

example : (type_of% (det_mul (k := k) (α := α) (R := R))) = Statement.DetMul k α R := rfl
example : (type_of% (sum_normSq (k := k) (α := α))) = Statement.SumNormSq k α := rfl
example : (type_of% (sum_normSq_parseval (k := k) (α := α))) = Statement.ParsevalSum k α := rfl

end

example : (type_of% @cauchyBinet36) = (type_of% @Frames36.cauchyBinet) := rfl

end RectangularCB
