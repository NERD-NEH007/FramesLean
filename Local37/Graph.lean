import Local37.Geometry
import Local37.FourierSplit
import Local37.Compact
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Local37
open Matrix
local notation "A" => Frames37.F
local notation "B" => complement

theorem graph_exists (Y : Frame) (h : IsUnit (Y*Aᴴ).det) :
    ∃ C : Chart, Y = (Y*Aᴴ)*(A+C*B) := by
  let L := Y*Aᴴ
  refine ⟨L⁻¹*(Y*Bᴴ), ?_⟩
  change Y = L * (A + (L⁻¹ * (Y * Bᴴ)) * B)
  rw [Matrix.mul_add, ← Matrix.mul_assoc L, Matrix.mul_nonsing_inv_cancel_left _ _ h]
  change Y = Y*Aᴴ*A + Y*Bᴴ*B
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, resolution, Matrix.mul_one]

theorem chart_gram (C : Chart) :
    (A+C*B)*(A+C*B)ᴴ = 1+C*Cᴴ := by
  have hz : B*Aᴴ = 0 := by simpa using congrArg Matrix.conjTranspose cross_zero
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.add_mul, Matrix.mul_add,
    Frames37.parseval]
  rw [← Matrix.mul_assoc A, cross_zero, Matrix.zero_mul, zero_add, Matrix.mul_assoc C B Aᴴ,
    hz, Matrix.mul_zero, add_zero]
  congr 1
  calc C * B * (Bᴴ * Cᴴ) = C * (B * Bᴴ) * Cᴴ := by simp only [Matrix.mul_assoc]
       _ = C*Cᴴ := by rw [complement_parseval, Matrix.mul_one]

theorem normalization {Y : Frame} {L : Matrix (Fin 3) (Fin 3) ℂ} {C : Chart}
    (hy : Y*Yᴴ=1) (he : Y=L*(A+C*B)) :
    Complex.normSq L.det * (1+C*Cᴴ).det.re = 1 := by
  rw [he,Matrix.conjTranspose_mul] at hy
  have hh : L * ((A+C*B)*(A+C*B)ᴴ) * Lᴴ = 1 := by simpa only [Matrix.mul_assoc] using hy
  rw [chart_gram] at hh
  have hd := congrArg Matrix.det hh
  simp only [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hd
  rw [mul_right_comm, Complex.star_def, Complex.mul_conj] at hd
  simpa using congrArg Complex.re hd

theorem radius_bound {Y : Frame} {L : Matrix (Fin 3) (Fin 3) ℂ} {C : Chart}
    (hy : Y*Yᴴ=1) (he : Y=L*(A+C*B))
    (ho : 1-(9/41:ℝ)^2 ≤ Complex.normSq L.det) : frobSq C ≤ (9/40:ℝ)^2 := by
  have hn := normalization hy he
  have hg := graph_det_lower C
  have hp : 0 ≤ (1+C*Cᴴ).det.re := by
    rw [frob_entries] at hg
    have h0 : 0 ≤ ∑ i, ∑ j, Complex.normSq (C i j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr ho) hp]

theorem chart_zero {Y : Frame} {L : Matrix (Fin 3) (Fin 3) ℂ}
    (hy : Y*Yᴴ=1) (he : Y=L*A) :
    ∃ U : Matrix.unitaryGroup (Fin 3) ℂ, Y=(U : Matrix _ _ ℂ)*A := by
  refine ⟨⟨L, Matrix.mem_unitaryGroup_iff.mpr ?_⟩,he⟩
  rw [he,Matrix.conjTranspose_mul] at hy
  change L*Lᴴ=1
  calc _ = L*(A*Aᴴ)*Lᴴ := by rw [Frames37.parseval,Matrix.mul_one]
       _ = 1 := by simpa only [Matrix.mul_assoc] using hy

theorem strict_minor {Y : Frame} {L : Matrix (Fin 3) (Fin 3) ℂ} {C : Chart}
    (cert : ChartCertificate) (hy : Y*Yᴴ=1) (he : Y=L*(A+C*B))
    (hc : Horizontal C) (hn : C ≠ 0) (hr : frobSq C ≤ (9/40:ℝ)^2) :
    Frames37.minN Y < 1/49 := by
  obtain ⟨t,ht,hlt⟩ := cert C hc hn hr
  have heq := normalization hy he
  have hp : 0 < Complex.normSq L.det := by
    rcases (Complex.normSq_nonneg L.det).lt_or_eq with h|h
    · exact h
    · rw [← h,zero_mul] at heq; norm_num at heq
  have hc' : Frames37.tripleN Y t = Complex.normSq L.det * Frames37.tripleN (A+C*B) t := by
    unfold Frames37.tripleN
    rw [he, show (L*(A+C*B)).submatrix id (Frames37.columns t) =
        L*(A+C*B).submatrix id (Frames37.columns t) from rfl, Matrix.det_mul, Complex.normSq_mul]
  have hm : Frames37.minN Y ≤ Frames37.tripleN Y t := Finset.inf'_le _ ht
  nlinarith [mul_pos hp (sub_pos.mpr hlt)]
end Local37
