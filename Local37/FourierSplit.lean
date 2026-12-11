import Local37.Statement
import Frames37.Fourier

namespace Local37
open Matrix Frames37
private def freq (i : Fin 7) : K := Fin.addCases (motive := fun _ => K) Frames37.row (![0,3,5,6] : Fin 4 → K) i
private noncomputable def fourier : Matrix (Fin 7) (Fin 7) ℂ :=
  fun i j => scale * e (freq i * idx j)

private theorem orthogonal : fourier * fourierᴴ = 1 := by
  have hinj : Function.Injective freq := by decide +kernel
  ext i j
  have hs := AddChar.sum_mulShift (freq i - freq j) (ZMod.isPrimitive_stdAddChar 7)
  have ht : (∑ k : Fin 7, e (freq i * idx k) * star (e (freq j * idx k))) =
      if i = j then (7:ℂ) else 0 := by
    simp only [Complex.star_def, conj_e, ← AddChar.map_add_eq_mul]
    convert! hs using 1
    · apply Finset.sum_congr rfl
      intro k _
      congr 1
      change freq i * (show K from k) + -(freq j * (show K from k)) = (show K from k) * _
      ring
    · simp [sub_eq_zero, hinj.eq_iff, ZMod.card]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourier, star_mul']
  simp_rw [show ∀ x y : ℂ, scale * x * (star scale * star y) = (scale*star scale)*(x*star y)
    from fun _ _ => by ring, ← Finset.mul_sum, scale_prod, ht]
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

private theorem upper (i : Fin 3) (j : Fin 7) : fourier (Fin.castAdd 4 i) j = F i j := by
  simp [fourier,freq,F,D]
private theorem lower (i : Fin 4) (j : Fin 7) : fourier (Fin.natAdd 3 i) j = complement i j := by
  simp [fourier,freq,complement]

theorem resolution : Fᴴ * F + complementᴴ * complement = 1 := by
  have hh := mul_eq_one_comm.mp orthogonal
  ext i j
  have h := congrFun (congrFun hh i) j
  change (∑ k : Fin (3+4), star (fourier k i) * fourier k j) = _ at h
  rw [Fin.sum_univ_add] at h
  simp only [upper,lower] at h
  exact h

theorem cross_zero : F * complementᴴ = 0 := by
  ext i j
  have h := congrFun (congrFun orthogonal (Fin.castAdd 4 i)) (Fin.natAdd 3 j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, upper,lower] at h
  rw [Matrix.one_apply_ne (by intro eq; have v := congrArg Fin.val eq; simp at v; omega)] at h
  exact h

theorem complement_parseval : complement * complementᴴ = 1 := by
  ext i j
  have h := congrFun (congrFun orthogonal (Fin.natAdd 3 i)) (Fin.natAdd 3 j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, lower, Matrix.one_apply,Fin.natAdd_inj] at h
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
end Local37
