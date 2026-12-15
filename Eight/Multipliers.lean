import Eight.Ascent
import Eight.Alternative

/-! Symmetric contact multipliers for arbitrary maximizing frames. -/
namespace Eight
noncomputable section
open Finset

structure Stress (f : Family) (a : Site → Site → ℝ) : Prop where
  symm : ∀ i j, a i j = a j i
  nn : ∀ i j, 0 ≤ a i j
  supported : ∀ i j, a i j ≠ 0 → i ≠ j ∧ readSq (f i) (f j) = opt
  first : ∀ i v, ∑ j, a i j * kick (f i) v (f j) = opt * flow (f i) v

theorem stress_exists {f : Family} (hf : Optimal f) : ∃ a, Stress f a := by
  obtain ⟨b,hb,hz,hs,h⟩ := alternative
    (fun e : Site × Site => e.1 ≠ e.2 ∧ readSq (f e.1) (f e.2) = opt) (scores f)
    (no_ascent hf)
  let a := fun i j => b (i,j) + b (j,i)
  refine ⟨a,fun i j => add_comm _ _,fun i j => add_nonneg (hb _) (hb _),?_,?_⟩
  · intro i j hn
    by_contra bad
    have ba : b (i,j) = 0 := hz _ bad
    have bb : b (j,i) = 0 := by
      apply hz
      rintro ⟨ne,eq⟩
      exact bad ⟨ne.symm,(read_sym _ _).trans eq⟩
    exact hn (by simp [a,ba,bb])
  · intro i v
    let H : Family := fun k => if k = i then v else 0
    have e : changeWt f H = flow (f i) v := by
      unfold changeWt
      rw [sum_eq_single i]
      · simp [H]
      · intro j _ hji
        simp [H,hji,flow,rp]
      · simp
    have k (x y) : kick (f x) (H x) (f y) =
        if x = i then kick (f i) v (f y) else 0 := by
      by_cases hx : x = i
      · subst x; simp [H]
      · simp [H,hx,kick,rp,wedge]
    have hh := h H
    change ∑ e : Site × Site, b e * score f H e.1 e.2 = 0 at hh
    simp only [score,e,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,hs,one_mul] at hh
    have one : (∑ x : Site × Site, b x * kick (f x.1) (H x.1) (f x.2)) =
        ∑ j, b (i,j) * kick (f i) v (f j) := by
      rw [Fintype.sum_prod_type,sum_comm]
      simp only [k,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
    have two : (∑ x : Site × Site, b x * kick (f x.2) (H x.2) (f x.1)) =
        ∑ j, b (j,i) * kick (f i) v (f j) := by
      rw [Fintype.sum_prod_type]
      simp only [k,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
    rw [one,two] at hh
    simp only [a,add_mul,sum_add_distrib]
    exact sub_eq_zero.mp hh

end
end Eight
