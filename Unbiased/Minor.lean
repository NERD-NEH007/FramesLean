import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

namespace Unbiased
open Matrix
noncomputable def scale : ℂ := (Real.sqrt 2 : ℂ)⁻¹
noncomputable def pair {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d ⊕ Fin d) ℂ := scale • (fun i j => Sum.elim (fun k => (1 : Matrix (Fin d) (Fin d) ℂ) i k) (H i) j : Matrix (Fin d) (Fin d ⊕ Fin d) ℂ)

/-- Row ordering e puts the selected identity columns first. The remaining rows
and the chosen right columns form an arbitrary square minor, including size zero. -/
theorem paired_minor {d : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H : Matrix (Fin d) (Fin d) ℂ) (e : (ι ⊕ κ) ≃ Fin d) (v : κ ↪ Fin d) :
    Complex.normSq ((pair H).submatrix e
      (Sum.elim (fun i => Sum.inl (e (Sum.inl i))) (fun j => Sum.inr (v j)))).det =
    (1/2:ℝ)^d * Complex.normSq (H.submatrix (fun j => e (Sum.inr j)) v).det := by
  let B := H.submatrix (fun i => e (Sum.inl i)) v
  let D := H.submatrix (fun i => e (Sum.inr i)) v
  have h : (pair H).submatrix e
      (Sum.elim (fun i => Sum.inl (e (Sum.inl i))) (fun j => Sum.inr (v j))) =
      scale • Matrix.fromBlocks 1 B 0 D := by
    ext i j
    rw [Matrix.submatrix_apply,Matrix.smul_apply]
    change scale * _ = scale * _
    congr 1
    cases i <;> cases j <;> simp [Matrix.fromBlocks,B,D,Matrix.one_apply,e.injective.eq_iff]
  have hcard : Fintype.card (ι ⊕ κ)=d := (Fintype.card_congr e).trans (Fintype.card_fin d)
  have hn : Complex.normSq scale=1/2 := by
    rw [scale,Complex.normSq_inv,Complex.normSq_ofReal,← sq,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h,Matrix.det_smul,hcard,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,
    Complex.normSq_mul,map_pow,hn]
end Unbiased
