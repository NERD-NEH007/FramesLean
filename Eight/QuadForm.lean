import Eight.OneBit

/-! A contact quadrilateral and the sign detected by a supporting form. -/
namespace Eight.Quad
noncomputable section
open Rim

structure Face (x y a b : V) where
  f : Form
  fx : f x = 0
  fy : f y = 0
  fa : 0 < f a
  fb : 0 < f b

structure Square (x y a b : V) where
  xy : Face x y a b
  ab : Face a b x y
  xa : Face x a y b
  yb : Face y b x a

variable {x y a b z : V}

structure Outside (S : Square x y a b) (z : V) : Prop where
  xy : 0 < S.xy.f z
  ab : 0 < S.ab.f z
  xa : 0 < S.xa.f z
  yb : 0 < S.yb.f z

structure Support (x y a b z : V) (L : Form) : Prop where
  lx : 0 ≤ L x
  ly : 0 ≤ L y
  la : 0 < L a
  lb : 0 < L b
  lz : L z = 0

variable {S : Square x y a b} {L : Form}

private theorem coeff (o : Outside S z) (p : Support x y a b z L)
    (h k l w : ℝ) (hw : 0 ≤ w)
    (rel : ∀ F : Form, h * F x + k * (L a * F y - L y * F a) + l * F b + w * F z = 0) :
    h = 0 ∧ k = 0 ∧ l = 0 ∧ w = 0 := by
  have f := rel L
  have u := rel S.ab.f
  have v := rel S.xy.f
  have r := rel S.xa.f
  have s := rel S.yb.f
  simp only [p.lz,mul_comm (L y) (L a),sub_self,S.ab.fx,S.ab.fy,S.xy.fx,S.xy.fy,
    S.xa.fx,S.xa.fy,S.yb.fx,S.yb.fy,mul_zero,sub_zero,zero_sub,mul_neg,zero_add,add_zero] at f u v r s
  have nonneg : 0 ≤ h ∨ 0 ≤ l := by
    by_cases hh : 0 ≤ h
    · exact Or.inl hh
    exact Or.inr (nonneg_of_mul_nonneg_left (by
      linarith only [f,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hh) p.lx] :
      0 ≤ l * L b) p.lb)
  have kn : k ≤ 0 := by
    rcases nonneg with hh|hl
    · exact nonpos_of_mul_nonpos_left (by
        linarith only [u,mul_nonneg hh S.ab.fa.le,mul_nonneg hw o.ab.le] :
        k * (L a * S.ab.f y) ≤ 0) (mul_pos p.la S.ab.fb)
    exact nonpos_of_mul_nonpos_left (by
      linarith only [r,mul_nonneg hl S.xa.fb.le,mul_nonneg hw o.xa.le] :
      k * (L a * S.xa.f y) ≤ 0) (mul_pos p.la S.xa.fa)
  have hn : h ≤ 0 := nonpos_of_mul_nonpos_left (by
    linarith only [s,mul_nonneg hw o.yb.le,
      mul_nonpos_of_nonpos_of_nonneg kn (mul_nonneg p.ly S.yb.fb.le)] :
      h * S.yb.f x ≤ 0) S.yb.fa
  have ln : l ≤ 0 := nonpos_of_mul_nonpos_left (by
    linarith only [v,mul_nonneg hw o.xy.le,
      mul_nonpos_of_nonpos_of_nonneg kn (mul_nonneg p.ly S.xy.fa.le)] :
      l * S.xy.f b ≤ 0) S.xy.fb
  have l0 : l = 0 := (mul_eq_zero.mp (show l * L b = 0 by
    linarith only [f,mul_nonpos_of_nonpos_of_nonneg hn p.lx,
      mul_nonpos_of_nonpos_of_nonneg ln p.lb.le])).resolve_right p.lb.ne'
  have w0 : w = 0 := (mul_eq_zero.mp (show w * S.xy.f z = 0 by
    rw [l0,zero_mul] at v
    linarith only [v,mul_nonneg hw o.xy.le,
      mul_nonpos_of_nonpos_of_nonneg kn (mul_nonneg p.ly S.xy.fa.le)])).resolve_right o.xy.ne'
  have k0 : k = 0 := (mul_eq_zero.mp (show k * (L a * S.xa.f y) = 0 by
    simpa [l0,w0] using r)).resolve_right (mul_pos p.la S.xa.fa).ne'
  have h0 : h = 0 := (mul_eq_zero.mp (show h * S.ab.f x = 0 by
    simpa [k0,w0] using u)).resolve_right S.ab.fa.ne'
  exact ⟨h0,k0,l0,w0⟩

def test (x y a b : V) (L : Form) (z : V) :=
  vol x (L a • y - L y • a) b z

theorem nz (o : Outside S z) (p : Support x y a b z L) : test x y a b L z ≠ 0 := by
  let v : Fin 4 → V := ![x,L a • y - L y • a,b,z]
  have ind : LinearIndependent ℝ v := by
    by_contra dep
    obtain ⟨g,h,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
    have rel (F : Form) :
        g 0 * F x + g 1 * (L a * F y - L y * F a) + g 2 * F b + g 3 * F z = 0 := by
      simpa [v,Fin.sum_univ_succ,add_assoc] using congrArg F h
    have eq : g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 ∧ g 3 = 0 := by
      rcases le_total 0 (g 3) with w|w
      · exact coeff o p _ _ _ _ w rel
      simpa using coeff o p (-(g 0)) (-(g 1)) (-(g 2)) (-(g 3)) (neg_nonneg.mpr w)
        (fun F => by linarith only [rel F])
    obtain ⟨e,f,g',j⟩ := eq
    exact hi (by fin_cases i <;> assumption)
  have unit : IsUnit (Matrix.of v) := Matrix.linearIndependent_rows_iff_isUnit.mp ind
  exact ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero

end
end Eight.Quad
