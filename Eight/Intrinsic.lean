import Eight.ThreeAnchor
import Eight.PolarTriple

/-! Construct the two-dimensional pole chart by a mixed determinant identity.
No maximizing matrix or choice of complex lifts is necessary. -/
namespace Eight.Stationary
noncomputable section
open Polar Rebuild

variable (X : Stationary)

theorem ray_height (i j k x y : Site) :
    X.ray i j k x * X.ray i j k y + X.ht i j k x * X.ht i j k y =
    2*X.d i k*X.d j k * X.ray i j x y := by
  have f := (Model.mk X (Equiv.refl _)).height_product (i,j,k) x y
  simp only [Model.height,Model.form,Model.d,Model.factor,Equiv.refl_apply,gram4] at f
  simp only [ray,X.ds k i,X.ds k j,X.ds x i,X.ds x j,X.ds x k,X.ds y i,X.ds y j,X.ds y k] at *
  linear_combination f

theorem intrinsic : X.Phases := by
  intro i j
  by_cases e : i = j
  · subst j
    refine ⟨fun x => ⟨X.d i x,0⟩,fun x y => ?_⟩
    simp only [ip,ray,X.diag,X.ds x i]
    ring
  have third : ∃ k : Site, i ≠ k ∧ j ≠ k := by
    exact (by decide : ∀ x y : Site, ∃ k : Site, x ≠ k ∧ y ≠ k) i j
  obtain ⟨k,ik,jk⟩ := third
  let r := Real.sqrt (X.d i k*X.d j k)
  have hp := mul_pos (X.pos_d ik) (X.pos_d jk)
  have rp : 0 < r := Real.sqrt_pos.mpr hp
  have sq : r^2 = X.d i k*X.d j k := Real.sq_sqrt hp.le
  refine ⟨fun x => ⟨X.ray i j k x / (2*r),X.ht i j k x / (2*r)⟩,fun x y => ?_⟩
  dsimp only [ip]
  field_simp
  rw [sq]
  linarith only [X.ray_height i j k x y]

end
end Eight.Stationary
