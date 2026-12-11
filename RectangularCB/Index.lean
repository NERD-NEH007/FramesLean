module
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm

/-!
Each injection enumerates a unique column set in a unique permutation order.
-/

@[expose] public section
namespace RectangularCB
open Finset

/-- Index type of all k-element column sets, including the empty set for k = 0. -/
abbrev ColSet (k : ℕ) (α : Type*) [DecidableEq α] := {s : Finset α // s.card = k}

def cols {k : ℕ} {α : Type*} [LinearOrder α] (s : ColSet k α) : Fin k ↪o α :=
  s.val.orderEmbOfFin s.property

def enumerate {k : ℕ} {α : Type*} [LinearOrder α]
    (p : ColSet k α × Equiv.Perm (Fin k)) : Fin k ↪ α :=
  p.2.toEmbedding.trans (cols p.1).toEmbedding

private theorem image_enumerate {k : ℕ} {α : Type*} [LinearOrder α]
    (s : ColSet k α) (p : Equiv.Perm (Fin k)) :
    univ.image (enumerate (s,p)) = s.val := by
  change univ.image ((cols s) ∘ p) = s.val
  rw [← Finset.image_image, Finset.image_univ_of_surjective p.surjective]
  exact s.val.image_orderEmbOfFin_univ _

theorem enumerate_injective {k : ℕ} {α : Type*} [LinearOrder α] :
    Function.Injective (enumerate (k := k) (α := α)) := by
  rintro ⟨s,p⟩ ⟨t,q⟩ h
  have hst : s = t := Subtype.ext (by
    simpa only [image_enumerate] using congrArg (fun f : Fin k ↪ α => univ.image f) h)
  subst t
  congr 1
  ext1 i
  exact (cols s).injective (DFunLike.congr_fun h i)

theorem enumerate_surjective {k : ℕ} {α : Type*} [LinearOrder α] :
    Function.Surjective (enumerate (k := k) (α := α)) := by
  intro f
  let s : ColSet k α := ⟨univ.image f, by simp [card_image_of_injective _ f.injective]⟩
  let g (i : Fin k) : s.val := ⟨f i, mem_image_of_mem _ (mem_univ _)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j h
      exact f.injective (congrArg Subtype.val h)
    · rintro ⟨x,hx⟩
      obtain ⟨i,_,hi⟩ := mem_image.mp hx
      exact ⟨i, Subtype.ext hi⟩
  let p := (Equiv.ofBijective g hg).trans (s.val.orderIsoOfFin s.property).toEquiv.symm
  refine ⟨(s,p), ?_⟩
  ext1 i
  change ((s.val.orderIsoOfFin s.property) ((s.val.orderIsoOfFin s.property).symm (g i)) : α) = _
  rw [OrderIso.apply_symm_apply]

/-- An injection enumerates one column set in one permutation order. -/
noncomputable def enumeration {k : ℕ} {α : Type*} [LinearOrder α] :
    (ColSet k α × Equiv.Perm (Fin k)) ≃ (Fin k ↪ α) :=
  Equiv.ofBijective enumerate ⟨enumerate_injective, enumerate_surjective⟩

theorem enumeration_apply {k : ℕ} {α : Type*} [LinearOrder α] (s : ColSet k α)
    (p : Equiv.Perm (Fin k)) (i : Fin k) : enumeration (s,p) i = cols s (p i) := rfl

end RectangularCB
