import ETF6.Conference
import Frames36.Basic
import Mathlib.Tactic.Module

namespace ETF6
open Matrix
abbrev Frame := Matrix (Fin 3) (Fin 6) ℂ
def ETF (F : Frame) : Prop := F*Fᴴ=1 ∧ (∀ i,(Fᴴ*F) i i=1/2) ∧
  ∀ i j, i≠j → Complex.normSq ((Fᴴ*F) i j)=1/20
noncomputable def coeff : ℝ := 1/(2*Real.sqrt 5)
theorem coeff_pos : 0<coeff := by unfold coeff; positivity
theorem coeff_sq : coeff^2=1/20 := by simp [coeff,mul_pow,Real.sq_sqrt]; norm_num

theorem seidel_facts (F : Frame) (hF : ETF F) : ∃ C : Matrix (Fin 6) (Fin 6) ℂ,
    (∀ i,C i i=0) ∧ C.IsHermitian ∧ (∀ i j,i≠j → Complex.normSq (C i j)=1) ∧
    C*C=(5:ℂ) • 1 ∧ Fᴴ*F=(1/2:ℂ) • 1+(coeff:ℂ) • C := by
  obtain ⟨hp,hd,ho⟩ := hF
  let G := Fᴴ*F
  let S := G-(1/2:ℂ) • 1
  have hq : (coeff:ℂ)≠0 := by exact_mod_cast coeff_pos.ne'
  have hq2 : (coeff:ℂ)^2=1/20 := by rw [← Complex.ofReal_pow,coeff_sq]; norm_num
  have hh : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self _
  have gg : G*G=G := by
    change Fᴴ*F*(Fᴴ*F)=_
    rw [← Matrix.mul_assoc,Matrix.mul_assoc Fᴴ F Fᴴ,hp,Matrix.mul_one]
  let C := ((coeff:ℂ)⁻¹) • S
  refine ⟨C,?_,?_,?_,?_,?_⟩
  · intro i; simp [C,S,G,hd]
  · change (((coeff:ℂ)⁻¹) • S)ᴴ=_
    simp [C,S,hh.eq,Matrix.conjTranspose_smul]
  · intro i j hij
    change Complex.normSq (((coeff:ℂ)⁻¹)*(G i j-(1/2:ℂ)*(1:Matrix _ _ ℂ) i j))=1
    rw [Matrix.one_apply_ne hij,mul_zero,sub_zero,Complex.normSq_mul,Complex.normSq_inv,
      Complex.normSq_ofReal,← sq,coeff_sq,ho _ _ hij]
    norm_num
  · have ss : S*S=(1/4:ℂ) • 1 := by
      rw [show S=G-(1/2:ℂ) • 1 from rfl,sub_mul,mul_sub,mul_sub,gg,Matrix.mul_smul,Matrix.mul_one,
        Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.one_mul,smul_smul]
      module
    change ((coeff:ℂ)⁻¹ • S)*((coeff:ℂ)⁻¹ • S)=_
    rw [Matrix.smul_mul,Matrix.mul_smul,ss,smul_smul,smul_smul]
    congr 1
    field_simp
    linear_combination -20*hq2
  · change G=_ + (coeff:ℂ) • ((coeff:ℂ)⁻¹ • S)
    rw [smul_smul,mul_inv_cancel₀ hq,one_smul]
    dsimp [S]
    abel

theorem etf_triangle (F : Frame) (hF : ETF F) :
    ∃ C : Matrix (Fin 6) (Fin 6) ℂ, Fᴴ*F=(1/2:ℂ) • 1+(coeff:ℂ) • C ∧
      (∀ i,C i i=0) ∧ C.IsHermitian ∧ (∀ i j,i≠j → Complex.normSq (C i j)=1) ∧
      ∃ i j k : Fin 6, i<j ∧ j<k ∧ C i j*C j k*C k i = -1 := by
  obtain ⟨C,hd,hh,hn,hc,hg⟩ := seidel_facts F hF
  exact ⟨C,hg,hd,hh,hn,conference_triangle C hd hh hn hc⟩
end ETF6
