module
public import Frames37.Gram

/-!
Principal Gram determinants give the two possible squared Fourier minors.
-/

@[expose] public section
namespace Frames37
open Matrix
open scoped ComplexConjugate

private theorem period_det (x y z : Bool) :
    3*3*3 - 3*pick y*pick (!y) - pick x*pick (!x)*3 + pick x*pick y*pick z +
    pick (!z)*pick (!x)*pick (!y) - pick (!z)*3*pick z =
    if (x == y) && (y == z) then 14 else 7 := by
  have hb : B = -1-A := by linear_combination period_sum
  have ha : A^2 + A + 2 = 0 := by
    have h := period_prod
    rw [hb] at h
    linear_combination -h
  cases x <;> cases y <;> cases z <;> simp [pick, hb]
  all_goals try linear_combination 6 * ha
  all_goals linear_combination 10 * ha

theorem gram_minor {t : Triple} (ht : t ∈ triples) :
    ((Dᴴ * D).submatrix (columns t) (columns t)).det =
    if cycle t then 14 else 7 := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨hab,hbc⟩ := (Finset.mem_filter.mp ht).2
  have h₁ : a ≠ b := ne_of_lt hab
  have h₂ : b ≠ c := ne_of_lt hbc
  have h₃ : c ≠ a := (ne_of_lt (lt_trans hab hbc)).symm
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, columns, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, gram_diag, gram_edge h₁,
    gram_edge h₂, gram_edge h₃, gram_reverse h₁, gram_reverse h₂, gram_reverse h₃]
  exact period_det _ _ _

theorem minor_value {t : Triple} (ht : t ∈ triples) :
    tripleN F t = if cycle t then 2 / 49 else 1 / 49 := by
  let M := D.submatrix id (columns t)
  have hM : Mᴴ * M = (Dᴴ * D).submatrix (columns t) (columns t) := rfl
  have h := gram_minor ht
  rw [← hM, Matrix.det_mul, Matrix.det_conjTranspose] at h
  have hs : (F.submatrix id (columns t)).det = scale ^ 3 * M.det := by
    exact (Matrix.det_smul M scale).trans (by simp)
  apply Complex.ofReal_injective
  rw [tripleN, ← Complex.mul_conj, hs, map_mul, map_pow]
  change scale^3 * M.det * (star scale^3 * star M.det) = _
  have rearrange : scale^3 * M.det * (star scale^3 * star M.det) =
      (scale * star scale)^3 * (star M.det * M.det) := by ring
  rw [rearrange, scale_prod, h]
  split <;> norm_num

end Frames37
