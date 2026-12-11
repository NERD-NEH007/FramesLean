/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Chris Hughes, Anne Baanen
Modified 2026 for FramesLean (Ethan Hendren): rectangular Cauchy–Binet; see NOTICE.
-/
module
public import RectangularCB.Index
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
The rectangular Cauchy–Binet identity over a commutative ring follows by grouping injections in the determinant expansion.
-/

@[expose] public section
namespace RectangularCB
open Matrix Finset
variable {k : ℕ} {α R : Type*} [Fintype α] [LinearOrder α] [CommRing R]

/-- Distribute the column sums. Repeated columns vanish by alternation. -/
theorem det_mul_embeddings (A : Matrix (Fin k) α R) (B : Matrix α (Fin k) R) :
    (A * B).det = ∑ f : Fin k ↪ α, (A.submatrix id f).det * ∏ i, B (f i) i := by
  classical
  let w (f : Fin k → α) := (A.submatrix id f).det * ∏ i, B (f i) i
  calc
    _ = ∑ f : Fin k → α, w f := by
      simp only [w, Matrix.det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum,
        Fintype.piFinset_univ, sum_mul, prod_mul_distrib, Matrix.submatrix_apply, id_eq,
        mul_assoc]
      rw [Finset.sum_comm]
    _ = ∑ f : Fin k → α with Function.Injective f, w f := by
      apply (sum_subset (filter_subset _ _) ?_).symm
      intro f _ hf
      have hn : ¬ Function.Injective f := by simpa using hf
      obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hn
      have hz : (A.submatrix id f).det = 0 :=
        Matrix.det_zero_of_column_eq hne (fun r => congrArg (A r) he)
      simp [w, hz]
    _ = _ := by
      apply sum_bij (fun f hf => (⟨f, (mem_filter.mp hf).2⟩ : Fin k ↪ α))
      · intros; exact mem_univ _
      · intro f hf g hg h; exact congrArg DFunLike.coe h
      · intro f _
        exact ⟨f, mem_filter.mpr ⟨mem_univ _, f.injective⟩, rfl⟩
      · intros; rfl

/-- Rectangular Cauchy–Binet. Every k-element column set occurs once in increasing order. -/
theorem det_mul (A : Matrix (Fin k) α R) (B : Matrix α (Fin k) R) :
    (A * B).det = ∑ s : ColSet k α, (A.submatrix id (cols s)).det *
      (B.submatrix (cols s) id).det := by
  classical
  rw [det_mul_embeddings, ← enumeration.sum_comp]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  rw [Matrix.det_apply' (B.submatrix _ _), mul_sum]
  apply sum_congr rfl
  intro p _
  have hp : (A.submatrix id (enumeration (s,p))).det =
      (Equiv.Perm.sign p : R) * (A.submatrix id (cols s)).det :=
    Matrix.det_permute' p (A.submatrix id (cols s))
  rw [hp, mul_left_comm, mul_assoc]
  rfl

end RectangularCB
