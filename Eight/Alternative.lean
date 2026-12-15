import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field

/-! Finite-dimensional alternative with a prescribed active set. -/
namespace Eight
noncomputable section
open Finset

theorem alternative {E ι : Type} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (P : ι → Prop) (L : E →ₗ[ℝ] (ι → ℝ))
    (h : ¬ ∃ v, ∀ i, P i → 0 < L v i) :
    ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, ¬ P i → a i = 0) ∧
      ∑ i, a i = 1 ∧ ∀ v, ∑ i, a i * L v i = 0 := by
  classical
  let U : Set (ι → ℝ) := {x | ∀ i, P i → 0 < x i}
  have ho : IsOpen U := by
    have he : U = ⋂ (i : ι) (_ : P i), {x : ι → ℝ | 0 < x i} := by
      ext x
      simp [U]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (continuous_apply i)
  have hc : Convex ℝ U := by
    intro x hx y hy a b ha hb hab i hi
    exact (convex_Ioi (𝕜 := ℝ) (0 : ℝ)) (hx i hi) (hy i hi) ha hb hab
  have hd : Disjoint U (↑(LinearMap.range L) : Set (ι → ℝ)) := by
    rw [Set.disjoint_left]
    rintro _ hu ⟨v,rfl⟩
    exact h ⟨v,hu⟩
  obtain ⟨f,u,hu,hf⟩ := geometric_hahn_banach_open hc ho (LinearMap.range L).convex hd
  have hu0 : u ≤ 0 := by simpa using hf 0 (Submodule.zero_mem _)
  let g := -f
  have gp (x) (hx : x ∈ U) : 0 < g x := by
    change 0 < -f x
    exact neg_pos.mpr ((hu x hx).trans_le hu0)
  have gz (v : E) : g (L v) = 0 := by
    by_contra hn
    let r := (1-u) / g (L v)
    have hl := hf (L (r • v)) ⟨_,rfl⟩
    have he : g (L (r • v)) = 1-u := by
      rw [map_smul, map_smul, smul_eq_mul]; exact div_mul_cancel₀ _ hn
    change -f (L (r • v)) = 1-u at he
    linarith
  let e (i : ι) : ι → ℝ := Pi.single i 1
  let z : ι → ℝ := fun _ => 1
  have hz : 0 < g z := gp z (fun _ _ => zero_lt_one)
  have nn (x : ι → ℝ) (hx : ∀ i, P i → 0 ≤ x i) : 0 ≤ g x := by
    by_contra! hn
    let r := g z / (-g x)
    have hr : 0 < r := div_pos hz (neg_pos.mpr hn)
    have h1 : z + r • x ∈ U := by
      intro i hi
      exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hr.le (hx _ hi))
    have h2 := gp _ h1
    rw [map_add,map_smul,smul_eq_mul] at h2
    have h3 : r * -g x = g z := div_mul_cancel₀ _ (neg_pos.mpr hn).ne'
    linarith
  have en (i) : 0 ≤ g (e i) := by
    apply nn
    intro j _
    simp [e, Pi.single_apply]
    split <;> simp
  have decomp (x : ι → ℝ) : ∑ i, g (e i) * x i = g x := by
    have ex : ∑ i, x i • e i = x := by
      funext j
      simp [Finset.sum_apply,e,Pi.single_apply]
    conv_rhs => rw [← ex, map_sum]
    simp [map_smul, smul_eq_mul,mul_comm]
  refine ⟨fun i => g (e i) / g z, fun i => div_nonneg (en i) hz.le, ?_, ?_, ?_⟩
  · intro i hi
    have hh : 0 ≤ g (-e i) := by
      apply nn
      intro j hj
      have ne : j ≠ i := fun eq => hi (eq ▸ hj)
      simp [e,ne]
    rw [map_neg] at hh
    change g (e i) / g z = 0
    rw [show g (e i) = 0 by linarith [en i],zero_div]
  · have he := decomp z
    simp only [show ∀ i, z i = 1 from fun i => rfl, mul_one] at he
    rw [← sum_div,he,div_self hz.ne']
  · intro v
    simp only [div_mul_eq_mul_div, ← sum_div,decomp,gz,zero_div]

end
end Eight
