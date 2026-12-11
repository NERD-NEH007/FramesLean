module
public import FramesCeiling.Objective
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Extend an indexed Parseval family of rows to a square unitary with the specified row labels. -/
public section
namespace CeilingProof
open Matrix
open scoped InnerProductSpace

theorem complete_rows {d n} (F : Mat d n) (hF : F * Fᴴ = 1) (e : Fin d ↪ Fin n) :
    ∃ U : Mat n n, U * Uᴴ = 1 ∧ ∀ i, U (e i) = F i := by
  classical
  let r (i : Fin d) : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (F i)
  let v := Function.extend e r (fun _ => 0)
  let s := Set.range e
  have hv (i : Fin d) : v (e i) = r i := e.injective.extend_apply _ _ _
  have hn : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩
    change inner ℂ (v (e i)) (v (e j)) = _
    rw [hv, hv]
    change (F * Fᴴ) j i = _
    rw [hF, Matrix.one_apply]
    by_cases h : i = j
    · subst j; simp
    · rw [if_neg (Ne.symm h), if_neg (fun hsub => h (e.injective (congrArg Subtype.val hsub)))]
  obtain ⟨b,hb⟩ := hn.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U : Mat n n := fun i j => b i j
  refine ⟨U, ?_, ?_⟩
  · ext i j
    change inner ℂ (b j) (b i) = (1 : Mat n n) i j
    rw [b.inner_eq_ite, Matrix.one_apply]
    simp only [eq_comm]
  · intro i
    funext j
    have hi := hb (e i) ⟨i,rfl⟩
    rw [hv] at hi
    exact congrArg (fun z : EuclideanSpace ℂ (Fin n) => z j) hi

end CeilingProof
