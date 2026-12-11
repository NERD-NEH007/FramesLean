import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Local37.Statement
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Local37
open Matrix
open scoped ComplexOrder
theorem frob_entries {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    frobSq X = ∑ i, ∑ j, Complex.normSq (X i j) := by
  simp [frobSq, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.mul_conj, Complex.re_sum]

private theorem proj_sq {Z : Frame} (hz : Z * Zᴴ = 1) :
    Zᴴ * Z * (Zᴴ * Z) = Zᴴ * Z := by
  calc _ = Zᴴ * (Z * Zᴴ) * Z := by simp only [Matrix.mul_assoc]
       _ = _ := by rw [hz, Matrix.mul_one]

theorem chord_trace (Y Z : Frame) (hy : Y * Yᴴ = 1) (hz : Z * Zᴴ = 1) :
    chordSq Y Z = 3 - frobSq (Y * Zᴴ) := by
  have hcross : (Yᴴ * Y * (Zᴴ * Z)).trace = ((Y * Zᴴ) * (Y * Zᴴ)ᴴ).trace := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Yᴴ]
    simp only [Matrix.mul_assoc]
  have ht (X : Frame) (hX : X * Xᴴ = 1) : (Xᴴ * X).trace = 3 := by
    rw [Matrix.trace_mul_comm, hX, Matrix.trace_one]
    norm_num
  unfold chordSq frobSq
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    sub_mul, mul_sub, Matrix.trace_sub, proj_sq hy, proj_sq hz, ht Y hy, ht Z hz]
  rw [Matrix.trace_mul_comm (Zᴴ * Z) (Yᴴ * Y), hcross]
  simp only [Complex.sub_re]
  norm_num
  ring

private theorem det_shift (G : Matrix (Fin 3) (Fin 3) ℂ) (h : G.IsHermitian) (t : ℂ) :
    ((Matrix.scalar (Fin 3) t) - G).det = ∏ i, (t - (h.eigenvalues i : ℂ)) := by
  rw [← Matrix.eval_charpoly, h.charpoly_eq]
  simp [Fin.prod_univ_three]

private theorem trace_eigs {G : Matrix (Fin 3) (Fin 3) ℂ} (h : G.IsHermitian) :
    G.trace.re = h.eigenvalues 0 + h.eigenvalues 1 + h.eigenvalues 2 := by
  rw [h.trace_eq_sum_eigenvalues, Fin.sum_univ_three]
  simp

/-- The determinant overlap bounds the squared distance deficit for any two Parseval frames. -/
theorem overlap_lower (Y Z : Frame) (hy : Y * Yᴴ = 1) (hz : Z * Zᴴ = 1)
    (near : chordSq Y Z ≤ 1) : 1 - chordSq Y Z ≤ Complex.normSq (Y * Zᴴ).det := by
  let L := Y * Zᴴ
  let G := 1 - L * Lᴴ
  let E := Y * (1 - Zᴴ * Z)
  have he : E * Eᴴ = G := by
    have hproj : (1-Zᴴ*Z)*(1-Zᴴ*Z) = 1-Zᴴ*Z := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, proj_sq hz]; abel
    change Y * (1 - Zᴴ * Z) * (Y * (1 - Zᴴ * Z))ᴴ = 1 - (Y * Zᴴ) * (Y * Zᴴ)ᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose]
    calc _ = Y * ((1-Zᴴ*Z)*(1-Zᴴ*Z)) * Yᴴ := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [hproj, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hy]; simp only [Matrix.mul_assoc]
  have hg : G.PosSemidef := he ▸ Matrix.posSemidef_self_mul_conjTranspose E
  have ht : G.trace.re = chordSq Y Z := by
    rw [chord_trace Y Z hy hz]
    simp [G,L,frobSq,Matrix.trace_one]
  have ht' := trace_eigs hg.isHermitian
  let a := hg.isHermitian.eigenvalues
  change G.trace.re = a 0 + a 1 + a 2 at ht'
  have ha (i) : 0 ≤ a i := hg.eigenvalues_nonneg i
  have hb : a 2 ≤ 1 := by linarith [ha 0, ha 1]
  have prod := det_shift G hg.isHermitian 1
  have hg' : (Matrix.scalar (Fin 3) (1:ℂ)) - G = L * Lᴴ := by simp [G]
  rw [hg', Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj,
    Fin.prod_univ_three] at prod
  have pr : Complex.normSq L.det = (1-a 0)*(1-a 1)*(1-a 2) := by exact_mod_cast prod
  change 1 - chordSq Y Z ≤ Complex.normSq L.det
  rw [pr]
  nlinarith [mul_nonneg (mul_nonneg (ha 0) (ha 1)) (sub_nonneg.mpr hb),
    mul_nonneg (ha 0) (ha 2), mul_nonneg (ha 1) (ha 2)]

theorem graph_det_lower (C : Chart) : 1 + frobSq C ≤ (1 + C*Cᴴ).det.re := by
  let G := C*Cᴴ
  have hg := Matrix.posSemidef_self_mul_conjTranspose C
  let a := hg.isHermitian.eigenvalues
  have ht := trace_eigs hg.isHermitian
  change frobSq C = a 0 + a 1 + a 2 at ht
  have he := det_shift G hg.isHermitian (-1)
  have hn : (Matrix.scalar (Fin 3) (-1:ℂ))-G = -(1+G) := by rw [map_neg, map_one]; abel
  rw [hn, Matrix.det_neg, Fintype.card_fin, Fin.prod_univ_three] at he
  have hp : (1+G).det = ((1+a 0)*(1+a 1)*(1+a 2) : ℝ) := by
    push_cast
    change (-1:ℂ)^3*(1+G).det = (-1-(a 0:ℂ))*(-1-(a 1:ℂ))*(-1-(a 2:ℂ)) at he
    linear_combination -he
  have hr := congrArg Complex.re hp
  change (1+G).det.re = _ at hr
  rw [show C*Cᴴ = G from rfl, hr, Complex.ofReal_re, ht]
  have ha (i) : 0 ≤ a i := hg.eigenvalues_nonneg i
  nlinarith [mul_nonneg (ha 0) (ha 1), mul_nonneg (ha 0) (ha 2), mul_nonneg (ha 1) (ha 2),
    mul_nonneg (mul_nonneg (ha 0) (ha 1)) (ha 2)]
end Local37
