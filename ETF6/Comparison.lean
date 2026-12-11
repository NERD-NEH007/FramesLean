import ETF6.Frame
import Mathlib.Tactic.FinCases

namespace ETF6
open Matrix
noncomputable def slice (F : Frame) (i j k : Fin 6) := F.submatrix id ![i,j,k]
noncomputable def block (x u : ℝ) (a b c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![↑x,↑u*a,↑u*star c;↑u*star a,↑x,↑u*b;↑u*c,↑u*star b,↑x]
private theorem det_block (x u : ℝ) (a b c : ℂ) (ha : Complex.normSq a=1)
    (hb : Complex.normSq b=1) (hc : Complex.normSq c=1) :
    (block x u a b c).det=((x^3-3*x*u^2+2*u^3*(a*b*c).re : ℝ) : ℂ) := by
  have unit (z : ℂ) (h : Complex.normSq z=1) : z*(starRingEnd ℂ) z=1 := by
    rw [Complex.mul_conj,h,Complex.ofReal_one]
  have sum := Complex.add_conj (a*b*c)
  simp only [map_mul,Complex.ofReal_mul,Complex.ofReal_ofNat] at sum
  rw [Matrix.det_fin_three]
  change (x:ℂ)*x*x-x*(u*b)*(u*star b)-(u*a)*(u*star a)*x+(u*a)*(u*b)*(u*c)+
    (u*star c)*(u*star a)*(u*star b)-(u*star c)*x*(u*c) = _
  push_cast
  simp only [Complex.star_def]
  linear_combination -(x:ℂ)*(u:ℂ)^2*(unit a ha) -(x:ℂ)*(u:ℂ)^2*(unit b hb)
    -(x:ℂ)*(u:ℂ)^2*(unit c hc) +(u:ℂ)^3*sum

theorem gram_formula (F : Frame) (C : Matrix (Fin 6) (Fin 6) ℂ)
    (hg : Fᴴ*F=(1/2:ℂ) • 1+(coeff:ℂ) • C) (hd : ∀ i,C i i=0)
    (hh : C.IsHermitian) (hn : ∀ i j,i≠j → Complex.normSq (C i j)=1)
    (i j k : Fin 6) (hij : i<j) (hjk : j<k) (t : ℝ) :
    ((slice F i j k)ᴴ*slice F i j k-(t:ℂ) • 1).det =
      (((1/2-t)^3-3*(1/2-t)*coeff^2+2*coeff^3*(C i j*C j k*C k i).re : ℝ) : ℂ) := by
  have hG : (slice F i j k)ᴴ*slice F i j k=(Fᴴ*F).submatrix ![i,j,k] ![i,j,k] := by
    ext m n; rfl
  rw [hG,hg]
  convert det_block (1/2-t) coeff (C i j) (C j k) (C k i)
    (hn _ _ hij.ne) (hn _ _ hjk.ne) (hn _ _ (hij.trans hjk).ne') using 2
  ext m n
  have hc (a b : Fin 6) : star (C a b)=C b a := congrFun (congrFun hh.eq b) a
  fin_cases m <;> fin_cases n <;>
    simp only [Matrix.sub_apply,Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    <;> simp [block,hd,hc,Matrix.one_apply,hij.ne,hij.ne',hjk.ne,hjk.ne',(hij.trans hjk).ne,(hij.trans hjk).ne']

private theorem re_bound {z : ℂ} (h : Complex.normSq z=1) : -1≤z.re := by
  rw [Complex.normSq_apply] at h
  nlinarith [sq_nonneg z.im,sq_nonneg (z.re+1)]

private theorem coeff_rad : coeff=Real.sqrt 5/10 := by
  unfold coeff
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have pos : 0<Real.sqrt 5 := by positivity
  field_simp
  nlinarith

theorem comparison (F : Frame) (hF : ETF F) :
    Frames36.minN F=(5-Real.sqrt 5)/100 ∧
    IsLeast {t : ℝ | ∃ i j k : Fin 6, i<j ∧ j<k ∧
      ((slice F i j k)ᴴ*slice F i j k-(t:ℂ) • 1).det=0} (1/2-1/Real.sqrt 5) := by
  obtain ⟨C,hg,hd,hh,hn,i,j,k,hij,hjk,hit⟩ := etf_triangle F hF
  have form := gram_formula F C hg hd hh hn
  have low (a b c : Fin 6) (hab : a<b) (hbc : b<c) : -1≤(C a b*C b c*C c a).re :=
    re_bound (by rw [map_mul,map_mul,hn _ _ hab.ne,hn _ _ hbc.ne,hn _ _ (hab.trans hbc).ne'];norm_num)
  have scalar (a b c : Fin 6) (hab : a<b) (hbc : b<c) :
      Frames36.N F a b c = 1/8-3/2*coeff^2+2*coeff^3*(C a b*C b c*C c a).re := by
    have g := form a b c hab hbc 0
    simp only [Complex.ofReal_zero,zero_smul,sub_zero,Matrix.det_mul,Matrix.det_conjTranspose,
      Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_inj] at g
    change Complex.normSq (slice F a b c).det=_
    rw [g]
    ring
  have hval : 1/8-3/2*coeff^2-2*coeff^3=(5-Real.sqrt 5)/100 := by
    rw [pow_succ coeff 2,coeff_sq,coeff_rad]; ring
  have eqt : 1/Real.sqrt 5=2*coeff := by unfold coeff; ring
  have w : (i,j,k)∈Frames36.triples := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,hjk⟩
  constructor
  · apply le_antisymm
    · apply (Finset.inf'_le _ w).trans
      rw [scalar i j k hij hjk,hit,← hval]; simp
    · apply Finset.le_inf'
      intro ⟨a,b,c⟩ ht
      obtain ⟨hab,hbc⟩ := (Finset.mem_filter.mp ht).2
      rw [scalar a b c hab hbc,← hval]
      nlinarith [mul_nonneg (pow_nonneg coeff_pos.le 3) (show 0≤(C a b*C b c*C c a).re+1 by linarith [low a b c hab hbc])]
  · constructor
    · refine ⟨i,j,k,hij,hjk,?_⟩
      rw [form _ _ _ hij hjk,hit,eqt,Complex.ofReal_eq_zero]; norm_num; ring
    · rintro t ⟨a,b,c,hab,hbc,he⟩
      rw [form _ _ _ hab hbc,Complex.ofReal_eq_zero] at he
      rw [eqt]
      by_contra! h
      let x := 1/2-t
      have h1 : 0<x-2*coeff := by dsimp [x]; linarith
      have h2 : 0<x+coeff := by linarith [coeff_pos]
      have h3 := mul_pos h1 (sq_pos_of_pos h2)
      have h4 := mul_nonneg (pow_nonneg coeff_pos.le 3) (show 0≤(C a b*C b c*C c a).re+1 by linarith [low a b c hab hbc])
      dsimp [x] at h3
      nlinarith
end ETF6
