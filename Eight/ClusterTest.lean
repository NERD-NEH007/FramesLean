import Eight.Cluster
import Eight.Drawing

namespace Eight
noncomputable section
open Finset Matrix FramesCeiling CeilingProof Filter
open scoped Topology

/-- Algebraic restrictions for every cluster meeting the rest of the graph
only through two specified sites. -/
def Stationary.ClusterTest (X : Stationary) : Prop :=
  ∀ (s : Finset Site) (a b : Site), a ≠ b →
    (∀ i ∈ s, ∀ k ∈ sᶜ, X.d i k = 1 → k = a ∨ k = b) →
    0 ≤ ∑ k ∈ sᶜ, ∑ i ∈ s, (X.d i b * X.d a k + X.d i a * X.d b k - X.d a b * X.d i k)

theorem cluster_test (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) {X : Stationary}
    (eq : ∀ i j, X.d i j * opt = readSq (colsOf F i) (colsOf F j)) : X.ClusterTest := by
  intro s a b ab closed
  let f := colsOf F
  have hp := opt_pos
  have pos : 0 < readSq (f a) (f b) := (mul_pos (X.pos_d ab) hp).trans_eq (eq _ _)
  have ne : wedge (f a) (f b) ≠ 0 := by
    intro z
    simp [readSq,z] at pos
  have ev := cluster_min F hf hm s a b ne (by
    intro i hi k hk ka kb
    have ik : i ≠ k := by rintro rfl; exact mem_compl.mp hk hi
    have lt : 1 < X.d i k := lt_of_le_of_ne (X.floor _ _ ik)
      (fun e => (closed i hi k hk e.symm).elim ka kb)
    exact (lt_mul_of_one_lt_left hp lt).trans_eq (eq _ _))
  let g := turnSet f s a b
  have ev' := (continuous_neg.continuousAt (x := (0 : ℝ))).eventually
    (show ∀ᶠ t in 𝓝 (-(0:ℝ)), costAcross f s ≤ costAcross (g t) s
      by simpa only [neg_zero] using ev)
  obtain ⟨t,⟨up,dn⟩,ht⟩ := ((ev.and ev').filter_mono nhdsWithin_le_nhds |>.and
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin)).exists
  let c := 2*(1-(spinPhase t).re)*opt^2
  have cp : 0 < c := mul_pos (spin_small ht) (by positivity)
  have step (i) (hi : i ∈ s) (k) (hk : k ∈ sᶜ) :
      readSq (f a) (f b) * (readSq (g t i) (g t k) + readSq (g (-t) i) (g (-t) k) -
        2*readSq (f i) (f k)) =
      c * (X.d i b * X.d a k + X.d i a * X.d b k - X.d a b * X.d i k) := by
    simp only [g,turnSet,if_pos hi,if_neg (mem_compl.mp hk)]
    rw [turn_pair _ _ _ _ _ ne]
    have q (x y) : X.d x y * opt = readSq (f x) (f y) := eq x y
    simp only [← q,c]
    ring
  have tot := sum_congr (s₁ := s) rfl fun i hi => sum_congr rfl (step i hi)
  simp only [← mul_sum,sum_sub_distrib,sum_add_distrib] at tot
  have low : 0 ≤ readSq (f a) (f b) *
      (costAcross (g t) s + costAcross (g (-t)) s - 2*costAcross f s) := by
    change costAcross f s ≤ costAcross (g t) s at up
    exact mul_nonneg pos.le (by linarith only [up,dn])
  unfold costAcross at low
  rw [tot] at low
  rw [sum_comm]
  simp only [← mul_sum,sum_sub_distrib,sum_add_distrib]
  exact nonneg_of_mul_nonneg_right low cp

end
end Eight
