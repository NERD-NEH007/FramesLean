import Eight.Variation

/-! A strict increase on all active pairs would improve the global optimum. -/
namespace Eight
noncomputable section
open Finset Filter Matrix TwoRow CeilingProof FramesCeiling
open scoped Topology

def Optimal (f : Family) : Prop :=
  totalWt f = 2 ∧ ∀ i j, i ≠ j → opt ≤ readSq (f i) (f j)

theorem optimal_of_matrix (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) : Optimal (colsOf F) := by
  choose p hp using fun i => sphere_of_column (F 0 i) (F 1 i)
  refine ⟨(balance hp hf).total, ?_⟩
  have hh : Floor F opt := by unfold opt; rw [← hm]; exact min_le F (by decide)
  exact (floor_iff_pairs F opt).mp hh

def run (f h : Family) (t : ℝ) : Family := f + t • h

theorem on_total (f h : Family) (t : ℝ) :
    totalWt (run f h t) = totalWt f + 2*t*changeWt f h + t^2*totalWt h := by
  have eq (u v : Col) : weight (u+t • v) = weight u + 2*t*flow u v + t^2*weight v := by
    simp only [weight,wt,flow,rp,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Complex.real_smul,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  simp only [run,totalWt,Pi.add_apply,Pi.smul_apply,eq,sum_add_distrib,← mul_sum,changeWt]

def drift (u v a b : Col) (t : ℝ) : ℂ :=
  wedge a v + wedge u b + t * wedge a b

def speed (f h : Family) (i j : Site) (t : ℝ) : ℝ :=
  let y := drift (f i) (f j) (h i) (h j) t
  let q := changeWt f h + t * totalWt h / 2
  2*rp (wedge (f i) (f j)) y + t * Complex.normSq y - opt * (2*q + t*q^2)

theorem run_read (f h : Family) (hf : Optimal f) (i j : Site) (t : ℝ) :
    readSq (run f h t i) (run f h t j) - opt * (totalWt (run f h t)/2)^2 =
      readSq (f i) (f j) - opt + t * speed f h i j t := by
  have eq : wedge (run f h t i) (run f h t j) =
      wedge (f i) (f j) + t * drift (f i) (f j) (h i) (h j) t := by
    simp only [run,Pi.add_apply,Pi.smul_apply,drift,wedge,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,Complex.real_smul]
    ring
  have sq (x y : ℂ) : Complex.normSq (x+t*y) =
      Complex.normSq x + 2*t*rp x y + t^2*Complex.normSq y := by
    simp only [rp,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [readSq,eq,sq,readSq,on_total,hf.1]
  unfold speed
  ring

theorem speed_zero (f h : Family) (i j : Site) : speed f h i j 0 = 2 * score f h i j := by
  have rev (u v : Col) : wedge v u = -wedge u v := by unfold wedge; ring
  simp only [speed,drift,Complex.ofReal_zero,zero_mul,add_zero,zero_div,score,kick,
    rev (f i) (f j),rev (f i) (h j),rp,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im]
  ring

theorem no_ascent {f : Family} (hf : Optimal f) :
    ¬ ∃ h, ∀ e : Site × Site, (e.1 ≠ e.2 ∧ readSq (f e.1) (f e.2) = opt) →
      0 < scores f h e := by
  rintro ⟨h,hh⟩
  have ok : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j : Site, i ≠ j →
      opt * (totalWt (run f h t)/2)^2 < readSq (run f h t i) (run f h t j) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ ne => (ne hij).elim
    have hc : Continuous (speed f h i j) := by
      unfold speed drift rp
      fun_prop
    rcases (hf.2 i j hij).eq_or_lt with eq|lt
    · have pos : 0 < speed f h i j 0 := by
        rw [speed_zero]
        exact mul_pos (by norm_num) (hh (i,j) ⟨hij,eq.symm⟩)
      have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < speed f h i j t :=
        (hc.continuousAt.eventually (eventually_gt_nhds pos)).filter_mono nhdsWithin_le_nhds
      have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      filter_upwards [he,ht] with t hs hp
      intro _
      rw [← sub_pos,run_read f h hf,← eq,sub_self,zero_add]
      exact mul_pos hp hs
    · have ct : Continuous (fun t => readSq (f i) (f j) - opt + t * speed f h i j t) :=
        continuous_const.add (continuous_id.mul hc)
      have hn : 0 < readSq (f i) (f j) - opt + 0 * speed f h i j 0 := by simpa using sub_pos.mpr lt
      have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < readSq (f i) (f j) - opt + t * speed f h i j t :=
        (ct.continuousAt.eventually (eventually_gt_nhds hn)).filter_mono nhdsWithin_le_nhds
      filter_upwards [he] with t ht
      intro _
      rwa [← sub_pos,run_read f h hf]
  obtain ⟨t,hpos⟩ := ok.exists
  exact trace_bound (run f h t) hpos

end
end Eight
