import Eight.Results

/-! Unconstrained column variations, evaluated against the trace bound. -/
namespace Eight
noncomputable section
open Finset Matrix FramesCeiling CeilingProof TwoRow

abbrev Site := Fin 8
abbrev Col := ℂ × ℂ
abbrev Family := Site → Col

def colsOf (F : Mat 2 8) : Family := fun i => (F 0 i,F 1 i)
def wedge (u v : Col) := u.1*v.2 - u.2*v.1
def readSq (u v : Col) := Complex.normSq (wedge u v)
def weight (u : Col) := wt u.1 u.2
def totalWt (f : Family) := ∑ i, weight (f i)
def rp (x y : ℂ) : ℝ := x.re*y.re+x.im*y.im
def flow (u v : Col) := rp u.1 v.1 + rp u.2 v.2
def kick (u h v : Col) := rp (wedge u v) (wedge h v)
def changeWt (f h : Family) := ∑ i, flow (f i) (h i)
def opt : ℝ := M ℂ 2 8

theorem opt_pos : 0 < opt := target_pos.trans_le global_bounds.1
theorem read_self (u : Col) : readSq u u = 0 := by simp [readSq,wedge,mul_comm]
theorem read_sym (u v : Col) : readSq u v = readSq v u := by
  rw [readSq,readSq,show wedge u v = -wedge v u by unfold wedge; ring]
  simp
theorem read_matrix (F : Mat 2 8) (i j : Site) : readSq (colsOf F i) (colsOf F j) = minor F i j :=
  (minor_eq F i j).symm

theorem trace_estimate (F : Mat 2 8) : mass F ≤ (totalWt (colsOf F)/2)^2 := by
  let a (i : Fin 2) := ∑ j, Complex.normSq (F i j)
  have diag (i : Fin 2) : (F*Fᴴ) i i = (a i : ℂ) := by
    simp [Matrix.mul_apply,Complex.mul_conj,a]
  have off : (F*Fᴴ) 1 0 = star ((F*Fᴴ) 0 1) := by
    simp [Matrix.mul_apply,star_sum,star_mul]
  have wt0 : totalWt (colsOf F) = a 0+a 1 := by
    simp [totalWt,weight,colsOf,wt,sum_add_distrib,a]
  rw [mass,Matrix.det_fin_two,diag,diag,off,Complex.star_def,Complex.mul_conj,
    ← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re,wt0]
  linarith only [sq_nonneg (a 0-a 1),Complex.normSq_nonneg ((F*Fᴴ) 0 1)]

theorem trace_bound (f : Family) :
    ¬ (∀ i j, i ≠ j → opt * (totalWt f/2)^2 < readSq (f i) (f j)) := by
  intro bad
  classical
  let F : Mat 2 8 := Matrix.of ![fun i => (f i).1,fun i => (f i).2]
  have cf : colsOf F = f := by funext i; rfl
  let _ := Fintype.ofFinite (Fin 2 ↪o Fin 8)
  obtain ⟨c,_,hc⟩ := Finset.exists_min_image univ (fun c : Fin 2 ↪o Fin 8 => minorSq F c)
    ⟨Fin.castLEOrderEmb (by decide : 2 ≤ 8),mem_univ _⟩
  have floor : Floor F (minorSq F c) := fun b => hc b (mem_univ b)
  have lt : opt * (totalWt (colsOf F)/2)^2 < minorSq F c := by
    rw [minor_det,cf]
    exact bad _ _ (c.injective.ne (by decide : (0 : Fin 2) ≠ 1))
  have hp : 0 < mass F := lt_of_lt_of_le
    ((mul_nonneg opt_pos.le (sq_nonneg _)).trans_lt lt) (floor_le_mass floor (by decide))
  obtain ⟨G,hg,hfloor⟩ := normalize_floor F floor hp
  have hi : minorSq F c / mass F ≤ opt :=
    le_csSup (floors_bddAbove 2 8 (by decide)) ⟨G,hg,hfloor⟩
  exact lt.not_ge (((div_le_iff₀ hp).mp hi).trans (mul_le_mul_of_nonneg_left (trace_estimate F) opt_pos.le))

def score (f h : Family) (i j : Site) : ℝ :=
  kick (f i) (h i) (f j) + kick (f j) (h j) (f i) - opt * changeWt f h

theorem kick_lin (u h k v : Col) (r : ℝ) :
    kick u (h + r • k) v = kick u h v + r * kick u k v := by
  have he : wedge (h + r • k) v = wedge h v + r * wedge k v := by
    simp only [wedge,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Complex.real_smul]
    ring
  simp only [kick,he,rp,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem flow_lin (u h k : Col) (r : ℝ) :
    flow u (h + r • k) = flow u h + r * flow u k := by
  simp only [flow,rp,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Complex.real_smul,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem score_lin (f h k : Family) (r : ℝ) (i j : Site) :
    score f (h + r • k) i j = score f h i j + r * score f k i j := by
  simp only [score,changeWt,Pi.add_apply,Pi.smul_apply,kick_lin,flow_lin,sum_add_distrib,← mul_sum]
  ring

def scores (f : Family) : Family →ₗ[ℝ] (Site × Site → ℝ) where
  toFun h e := score f h e.1 e.2
  map_add' h k := by
    funext e
    simpa using score_lin f h k 1 e.1 e.2
  map_smul' r k := by
    funext e
    have hz : score f 0 e.1 e.2 = 0 := by simp [score,kick,wedge,rp,changeWt,flow]
    simpa [hz,smul_eq_mul] using score_lin f 0 k r e.1 e.2

end
end Eight
