import Eight.Turn

/-! Rotate an arbitrary cluster while fixing both pole readings.
Only contacts from the cluster to the two poles are allowed across the cut. -/
namespace Eight
noncomputable section
open Finset Matrix FramesCeiling CeilingProof Filter
open scoped Topology

theorem turn_both (a b u v : Col) (t : ℝ) (ne : wedge a b ≠ 0) :
    readSq (turn u a b t) (turn v a b t) = readSq u v := by
  have e (c d : ℂ) : wedge (u+c • a) (v+d • a) =
      wedge u v+c*wedge a v-d*wedge a u := by
    simp only [wedge,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have p := plucker a b u v
  rw [show wedge a u = -wedge u a by unfold wedge; ring,
    show wedge b u = -wedge u b by unfold wedge; ring,
    show wedge b v = -wedge v b by unfold wedge; ring] at p
  have q : wedge (turn u a b t) (turn v a b t) = spinPhase t * wedge u v := by
    unfold turn
    rw [e,show wedge a u = -wedge u a by unfold wedge; ring]
    field_simp
    linear_combination (spinPhase t - 1) * p
  rw [readSq,q,map_mul,spin_unit,one_mul]
  rfl

def turnSet (f : Family) (s : Finset Site) (a b : Site) (t : ℝ) : Family :=
  fun i => if i ∈ s then turn (f i) (f a) (f b) t else f i

def costAcross (f : Family) (s : Finset Site) :=
  ∑ i ∈ s, ∑ k ∈ sᶜ, readSq (f i) (f k)

theorem cut_cost (f : Family) (s : Finset Site) :
    (∑ i, ∑ k, readSq (f i) (f k)) =
    (∑ i ∈ s, ∑ k ∈ s, readSq (f i) (f k)) +
    (∑ i ∈ sᶜ, ∑ k ∈ sᶜ, readSq (f i) (f k)) + 2*costAcross f s := by
  have e (i) : ∑ k, readSq (f i) (f k) = (∑ k ∈ s, readSq (f i) (f k)) +
      ∑ k ∈ sᶜ, readSq (f i) (f k) := (sum_add_sum_compl s _).symm
  have q : (∑ i ∈ sᶜ, ∑ k ∈ s, readSq (f i) (f k)) = costAcross f s := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact read_sym _ _
  rw [← sum_add_sum_compl s]
  simp only [e,sum_add_distrib,q]
  unfold costAcross
  ring

theorem cluster_min (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) (s : Finset Site) (a b : Site)
    (ne : wedge (colsOf F a) (colsOf F b) ≠ 0)
    (strict : ∀ i ∈ s, ∀ k ∈ sᶜ, k ≠ a → k ≠ b → opt < readSq (colsOf F i) (colsOf F k)) :
    ∀ᶠ t in 𝓝 (0:ℝ), costAcross (colsOf F) s ≤ costAcross (turnSet (colsOf F) s a b t) s := by
  let f := colsOf F
  have floor := (optimal_of_matrix F hf hm).2
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i k, i ∈ s → k ∈ sᶜ →
      opt ≤ readSq (turn (f i) (f a) (f b) t) (f k) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro k
    by_cases hi : i ∈ s
    case neg => exact Eventually.of_forall fun _ e => (hi e).elim
    by_cases hk : k ∈ sᶜ
    case neg => exact Eventually.of_forall fun _ _ e => (hk e).elim
    have ik : i ≠ k := by rintro rfl; exact mem_compl.mp hk hi
    by_cases ka : k = a
    · subst k
      exact Eventually.of_forall fun t _ _ => (floor _ _ ik).trans_eq (turn_fixed _ _ _ t ne).1.symm
    by_cases kb : k = b
    · subst k
      exact Eventually.of_forall fun t _ _ => (floor _ _ ik).trans_eq (turn_fixed _ _ _ t ne).2.symm
    let g := fun t => readSq (turn (f i) (f a) (f b) t) (f k)
    have spin : Continuous spinPhase := by
      have e : spinPhase = fun t : ℝ => (((1-t^2)/(1+t^2) : ℝ):ℂ) +
          ((2*t/(1+t^2) : ℝ):ℂ)*Complex.I := by
        funext t; exact (Complex.re_add_im (spinPhase t)).symm
      rw [e]
      fun_prop (disch := intros; positivity)
    have ct : Continuous g := by unfold g readSq turn wedge; fun_prop
    have h0 : opt < g 0 := by
      have z : spinPhase 0 = 1 := by apply Complex.ext <;> norm_num [spinPhase]
      simpa [g,turn,z] using strict i hi k hk ka kb
    filter_upwards [ct.continuousAt.eventually (eventually_gt_nhds h0)] with t ht
    exact fun _ _ => le_of_lt ht
  filter_upwards [ev] with t good
  let g := turnSet f s a b t
  have onS (i) (hi : i ∈ s) : g i = turn (f i) (f a) (f b) t := if_pos hi
  have off (i) (hi : i ∉ s) : g i = f i := if_neg hi
  have fl : ∀ i k, i ≠ k → opt ≤ readSq (g i) (g k) := by
    intro i k ik
    by_cases hi : i ∈ s <;> by_cases hk : k ∈ s
    · rw [onS i hi,onS k hk,turn_both _ _ _ _ _ ne]; exact floor _ _ ik
    · rw [onS i hi,off k hk]; exact good _ _ hi (mem_compl.mpr hk)
    · rw [off i hi,onS k hk,read_sym]; exact good _ _ hk (mem_compl.mpr hi)
    · rw [off i hi,off k hk]; exact floor _ _ ik
  have same (U : Finset Site) (hU : U = s ∨ U = sᶜ) :
      (∑ i ∈ U, ∑ k ∈ U, readSq (g i) (g k)) = ∑ i ∈ U, ∑ k ∈ U, readSq (f i) (f k) := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro k hk
    rcases hU with rfl | rfl
    · rw [onS i hi,onS k hk,turn_both _ _ _ _ _ ne]
    · rw [off i (mem_compl.mp hi),off k (mem_compl.mp hk)]
  have low := cost_floor g fl
  rw [cut_cost g s,same _ (Or.inl rfl),same _ (Or.inr rfl)] at low
  have orig : (∑ i, ∑ j, readSq (f i) (f j)) = 2 := by
    rw [show f = colsOf F from rfl,double_cost,mass,hf,Matrix.det_one,Complex.one_re,mul_one]
  rw [cut_cost f s] at orig
  change costAcross f s ≤ costAcross g s
  linarith only [low,orig]

end
end Eight
