import Eight.Replacement
import Eight.Phase

/-! A pair of finite phase changes replaces the second derivative. -/
namespace Eight
noncomputable section
open Finset Filter Matrix FramesCeiling CeilingProof
open scoped Topology

def spinPhase (t : ℝ) : ℂ := ⟨(1-t^2)/(1+t^2), 2*t/(1+t^2)⟩

theorem spin_unit (t : ℝ) : Complex.normSq (spinPhase t) = 1 := by
  simp only [Complex.normSq_apply,spinPhase]
  field_simp
  ring

theorem spin_small {t : ℝ} (ht : 0 < t) : 0 < 2*(1-(spinPhase t).re) := by
  apply mul_pos (by norm_num)
  apply sub_pos.mpr
  change (1-t^2)/(1+t^2) < 1
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

def turn (u a b : Col) (t : ℝ) : Col :=
  u + ((spinPhase t - 1) * wedge u b / wedge a b) • a

theorem turn_wedge (u a b v : Col) (t : ℝ) (ne : wedge a b ≠ 0) :
    wedge a b * wedge (turn u a b t) v =
      spinPhase t * (wedge u b * wedge a v) - wedge u a * wedge b v := by
  have add (c : ℂ) : wedge (u+c • a) v = wedge u v+c*wedge a v := by
    simp only [wedge,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have p := plucker a b u v
  rw [show wedge a u = -wedge u a by unfold wedge; ring,
    show wedge b u = -wedge u b by unfold wedge; ring] at p
  unfold turn
  rw [add, mul_add, ← mul_assoc, mul_div_cancel₀ _ ne, ← p]
  ring

theorem turn_fixed (u a b : Col) (t : ℝ) (ne : wedge a b ≠ 0) :
    readSq (turn u a b t) a = readSq u a ∧ readSq (turn u a b t) b = readSq u b := by
  have nz : Complex.normSq (wedge a b) ≠ 0 := by simpa using ne
  have self (v : Col) : wedge v v = 0 := by simp [wedge,mul_comm]
  constructor
  · apply mul_left_cancel₀ nz
    unfold readSq
    rw [← map_mul,turn_wedge _ _ _ _ _ ne, self,show wedge b a = - wedge a b by unfold wedge; ring]
    simp [map_mul, mul_comm]
  · apply mul_left_cancel₀ nz
    unfold readSq
    rw [← map_mul,turn_wedge _ _ _ _ _ ne,self]
    simp [map_mul, spin_unit,mul_comm]

private theorem reflected (t : ℝ) (x y : ℂ) :
    Complex.normSq (spinPhase t*x-y) + Complex.normSq (spinPhase (-t)*x-y) -
      2*Complex.normSq (x-y) =
    2*(1-(spinPhase t).re)*(Complex.normSq x+Complex.normSq y-Complex.normSq (x-y)) := by
  have eq (v : ℂ) : Complex.normSq (v-y) =
      Complex.normSq v + Complex.normSq y - 2*rp v y := by
    simp only [rp,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    ring
  have rev : spinPhase (-t) = star (spinPhase t) := by
    apply Complex.ext <;> simp [spinPhase,neg_div]
  rw [eq,eq,eq,map_mul,map_mul,spin_unit,spin_unit,rev]
  simp only [rp,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.normSq_apply]
  ring

theorem turn_pair (u a b v : Col) (t : ℝ) (ne : wedge a b ≠ 0) :
    readSq a b * (readSq (turn u a b t) v + readSq (turn u a b (-t)) v - 2*readSq u v) =
    2*(1-(spinPhase t).re) * (readSq u b * readSq a v + readSq u a * readSq b v -
      readSq a b * readSq u v) := by
  have e := reflected t (wedge u b * wedge a v) (wedge u a * wedge b v)
  have z : spinPhase 0 = 1 := by apply Complex.ext <;> norm_num [spinPhase]
  have q := turn_wedge u a b v 0 ne
  rw [z, one_mul,show turn u a b 0 = u by simp [turn,z]] at q
  rw [← q, ← turn_wedge u a b v t ne, ← turn_wedge u a b v (-t) ne] at e
  simp only [map_mul] at e
  unfold readSq
  linarith only [e]

theorem turn_eventually (f : Family) (i a b : Site)
    (ne : wedge (f a) (f b) ≠ 0)
    (ha : readSq (f i) (f a) = opt) (hb : readSq (f i) (f b) = opt)
    (strict : ∀ k, k ≠ i → k ≠ a → k ≠ b → opt < readSq (f i) (f k)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ k, k ≠ i → opt ≤ readSq (turn (f i) (f a) (f b) t) (f k) := by
  apply eventually_all.mpr
  intro k
  by_cases ki : k = i
  · exact Eventually.of_forall fun _ h => (h ki).elim
  by_cases ka : k = a
  · subst k
    exact Eventually.of_forall fun t _ => ((turn_fixed _ _ _ t ne).1.trans ha).ge
  by_cases kb : k = b
  · subst k
    exact Eventually.of_forall fun t _ => ((turn_fixed _ _ _ t ne).2.trans hb).ge
  let g := fun t => readSq (turn (f i) (f a) (f b) t) (f k)
  have spin : Continuous spinPhase := by
    have e : spinPhase = fun t : ℝ => (((1-t^2)/(1+t^2) : ℝ):ℂ) +
        ((2*t/(1+t^2) : ℝ):ℂ)*Complex.I := by
      funext t; exact (Complex.re_add_im (spinPhase t)).symm
    rw [e]
    fun_prop (disch := intros; positivity)
  have ct : Continuous g := by
    unfold g readSq turn wedge
    fun_prop
  have h0 : opt < g 0 := by
    have z : spinPhase 0 = 1 := by apply Complex.ext <;> norm_num [spinPhase]
    simpa [g,turn,z] using strict k ki ka kb
  filter_upwards [ct.continuousAt.eventually (eventually_gt_nhds h0)] with t ht
  exact fun _ => le_of_lt ht

end
end Eight
