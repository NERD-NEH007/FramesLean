import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Paley
open Matrix
abbrev Quad := Fin 8 × Fin 8 × Fin 8 × Fin 8
/-- Index 7 is the border. Reverse entries have opposite signs. -/
def sign (i j : Fin 8) : ℤ :=
  if i=j then 0 else if i=7 then 1 else if j=7 then -1 else
    if (j.val+7-i.val)%7 ∈ ([1,2,4] : List Nat) then 1 else -1

def quads : Finset Quad := Finset.univ.filter (fun (a,b,c,d) => a<b ∧ b<c ∧ c<d)
def cols (t : Quad) : Fin 4 → Fin 8 := ![t.1,t.2.1,t.2.2.1,t.2.2.2]
def pf (t : Quad) : ℤ :=
  let v := cols t
  sign (v 0) (v 1)*sign (v 2) (v 3) - sign (v 0) (v 2)*sign (v 1) (v 3) +
    sign (v 0) (v 3)*sign (v 1) (v 2)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
theorem sign_skew : ∀ i j, sign j i = -sign i j := by decide +kernel
theorem sign_sq : ∀ i j, i ≠ j → (sign i j)^2=1 := by decide +kernel
theorem conference : ∀ i j : Fin 8, (∑ k, sign i k * sign j k) = if i=j then 7 else 0 := by decide +kernel

theorem census : (quads.filter (fun t => (pf t)^2=1)).card=42 ∧
    (quads.filter (fun t => (pf t)^2=9)).card=28 ∧ quads.card=70 := by decide +kernel

noncomputable def z : ℂ := Complex.I / (Real.sqrt 7 : ℂ)
noncomputable def gram : Matrix (Fin 8) (Fin 8) ℂ := fun i j =>
  (1/2 : ℂ)*((if i=j then 1 else 0) + z*(sign i j : ℂ))

private def skewBlock (a b c d e f : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,a,b,c; -a,1,d,e; -b,-d,1,f; -c,-e,-f,1]

private theorem det_block (a b c d e f : ℂ) : (skewBlock a b c d e f).det =
    1+a^2+b^2+c^2+d^2+e^2+f^2+(a*f-b*e+c*d)^2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  change (-1)^0*1*(1*1*1-1*f*(-f)-d*(-d)*1+d*f*(-e)+e*(-d)*(-f)-e*1*(-e)) + (-1)^1*a*((-a)*1*1-(-a)*f*(-f)-d*(-b)*1+d*f*(-c)+e*(-b)*(-f)-e*1*(-c)) + (-1)^2*b*((-a)*(-d)*1-(-a)*f*(-e)-1*(-b)*1+1*f*(-c)+e*(-b)*(-e)-e*(-d)*(-c)) + (-1)^3*c*((-a)*(-d)*(-f)-(-a)*1*(-e)-1*(-b)*(-f)+1*1*(-c)+d*(-b)*(-e)-d*(-d)*(-c)) = _
  ring

theorem det_gram_quad (t : Quad) (ht : t ∈ quads) :
    (gram.submatrix (cols t) (cols t)).det = ((7 + (pf t : ℂ)^2)/784) := by
  let v := cols t
  let s := fun i j => (sign (v i) (v j) : ℂ)
  have inc : Function.Injective v := by
    obtain ⟨_,ha,hb,hc⟩ := Finset.mem_filter.mp ht
    apply StrictMono.injective
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exacts [ha,hb,hc]
  have sk (i j) : s j i = -s i j := by unfold s; rw [sign_skew, Int.cast_neg]
  have ss (i j) (h : i≠j) : (s i j)^2=1 := by
    unfold s
    exact_mod_cast sign_sq _ _ (inc.ne h)
  have diag' (i) : s i i=0 := by simp [s,sign]
  have he : gram.submatrix v v = (1/2 : ℂ) •
      skewBlock (z*s 0 1) (z*s 0 2) (z*s 0 3) (z*s 1 2) (z*s 1 3) (z*s 2 3) := by
    ext i j
    change (1/2:ℂ)*((if v i=v j then 1 else 0)+z*s i j) = _
    simp only [inc.eq_iff]
    fin_cases i <;> fin_cases j
    · change (1/2:ℂ)*((if (0:Fin 4)=0 then 1 else 0)+z*s 0 0) = (1/2:ℂ)*(1)
      simp [diag']
    · change (1/2:ℂ)*((if (0:Fin 4)=1 then 1 else 0)+z*s 0 1) = (1/2:ℂ)*(z*s 0 1)
      simp only [if_neg (by decide : (0:Fin 4) ≠ 1)]
      ring
    · change (1/2:ℂ)*((if (0:Fin 4)=2 then 1 else 0)+z*s 0 2) = (1/2:ℂ)*(z*s 0 2)
      simp only [if_neg (by decide : (0:Fin 4) ≠ 2)]
      ring
    · change (1/2:ℂ)*((if (0:Fin 4)=3 then 1 else 0)+z*s 0 3) = (1/2:ℂ)*(z*s 0 3)
      simp only [if_neg (by decide : (0:Fin 4) ≠ 3)]
      ring
    · change (1/2:ℂ)*((if (1:Fin 4)=0 then 1 else 0)+z*s 1 0) = (1/2:ℂ)*(-(z*s 0 1))
      simp only [if_neg (by decide : (1:Fin 4) ≠ 0),sk 0 1]
      ring
    · change (1/2:ℂ)*((if (1:Fin 4)=1 then 1 else 0)+z*s 1 1) = (1/2:ℂ)*(1)
      simp [diag']
    · change (1/2:ℂ)*((if (1:Fin 4)=2 then 1 else 0)+z*s 1 2) = (1/2:ℂ)*(z*s 1 2)
      simp only [if_neg (by decide : (1:Fin 4) ≠ 2)]
      ring
    · change (1/2:ℂ)*((if (1:Fin 4)=3 then 1 else 0)+z*s 1 3) = (1/2:ℂ)*(z*s 1 3)
      simp only [if_neg (by decide : (1:Fin 4) ≠ 3)]
      ring
    · change (1/2:ℂ)*((if (2:Fin 4)=0 then 1 else 0)+z*s 2 0) = (1/2:ℂ)*(-(z*s 0 2))
      simp only [if_neg (by decide : (2:Fin 4) ≠ 0),sk 0 2]
      ring
    · change (1/2:ℂ)*((if (2:Fin 4)=1 then 1 else 0)+z*s 2 1) = (1/2:ℂ)*(-(z*s 1 2))
      simp only [if_neg (by decide : (2:Fin 4) ≠ 1),sk 1 2]
      ring
    · change (1/2:ℂ)*((if (2:Fin 4)=2 then 1 else 0)+z*s 2 2) = (1/2:ℂ)*(1)
      simp [diag']
    · change (1/2:ℂ)*((if (2:Fin 4)=3 then 1 else 0)+z*s 2 3) = (1/2:ℂ)*(z*s 2 3)
      simp only [if_neg (by decide : (2:Fin 4) ≠ 3)]
      ring
    · change (1/2:ℂ)*((if (3:Fin 4)=0 then 1 else 0)+z*s 3 0) = (1/2:ℂ)*(-(z*s 0 3))
      simp only [if_neg (by decide : (3:Fin 4) ≠ 0),sk 0 3]
      ring
    · change (1/2:ℂ)*((if (3:Fin 4)=1 then 1 else 0)+z*s 3 1) = (1/2:ℂ)*(-(z*s 1 3))
      simp only [if_neg (by decide : (3:Fin 4) ≠ 1),sk 1 3]
      ring
    · change (1/2:ℂ)*((if (3:Fin 4)=2 then 1 else 0)+z*s 3 2) = (1/2:ℂ)*(-(z*s 2 3))
      simp only [if_neg (by decide : (3:Fin 4) ≠ 2),sk 2 3]
      ring
    · change (1/2:ℂ)*((if (3:Fin 4)=3 then 1 else 0)+z*s 3 3) = (1/2:ℂ)*(1)
      simp [diag']
  have h7 : (Real.sqrt 7 : ℂ)^2=7 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  have hz : z^2=(-1/7:ℂ) := by rw [z,div_pow,h7,Complex.I_sq]
  change (gram.submatrix v v).det = _
  rw [he, Matrix.det_smul,det_block]
  have pf' : (pf t : ℂ) = s 0 1*s 2 3-s 0 2*s 1 3+s 0 3*s 1 2 := by simp [pf,s,v]
  rw [show z*s 0 1*(z*s 2 3)-z*s 0 2*(z*s 1 3)+z*s 0 3*(z*s 1 2) = z^2*(pf t:ℂ) by rw [pf']; ring]
  simp only [Fintype.card_fin,mul_pow,hz,ss 0 1 (by decide),ss 0 2 (by decide),
    ss 0 3 (by decide), ss 1 2 (by decide),ss 1 3 (by decide),ss 2 3 (by decide)]
  ring

theorem minor_formula (F : Matrix (Fin 4) (Fin 8) ℂ) (hg : Fᴴ*F=gram) (t : Quad) (ht : t ∈ quads) :
    Complex.normSq (F.submatrix id (cols t)).det = (7 + (pf t : ℝ)^2)/784 := by
  let S := F.submatrix id (cols t)
  have h : Sᴴ*S = gram.submatrix (cols t) (cols t) := by rw [← hg]; rfl
  have he := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_conjTranspose,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    det_gram_quad _ ht] at he
  exact_mod_cast he
end Paley
