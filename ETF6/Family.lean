import ETF6.Dephased
import Mathlib.LinearAlgebra.Matrix.Hermitian

namespace ETF6
open Matrix
noncomputable def evaluation (w : Fin 11 → Circle) : PhaseMap where
  toFun v := ∑ i, v i • Additive.ofMul (w i)
  map_zero' := by simp
  map_add' v u := by simp [add_zsmul,Finset.sum_add_distrib]

private theorem basis_value (w : Fin 11 → Circle) (i : Fin 11) :
    value (evaluation w) (basis i) = w i := by
  change (∑ j : Fin 11, (if j=i then (1:ℤ) else 0) • Additive.ofMul (w j)).toMul=w i
  simp [ite_smul]

private theorem neg_value (f : PhaseMap) (x : V) : value f (-x)=(value f x)⁻¹ := congrArg Additive.toMul (map_neg f x)

theorem normalized_triangle (C : Matrix (Fin 6) (Fin 6) ℂ) (hd : ∀ i,C i i=0)
    (hh : C.IsHermitian) (hr : ∀ j, j≠0 → C 0 j=1)
    (hn : ∀ i j, i≠j → Complex.normSq (C i j)=1) (hc : C*C=(5:ℂ) • 1) :
    ∃ i j k : Fin 6, i<j ∧ j<k ∧ C i j*C j k*C k i = -1 := by
  let phase (i j : Fin 6) (h : i≠j) : Circle := ⟨C i j, by
    apply mem_sphere_zero_iff_norm.mpr
    have hsq := hn i j h
    rw [Complex.normSq_eq_norm_sq] at hsq
    nlinarith [norm_nonneg (C i j)]⟩
  let w : Fin 11 → Circle := ![-1,phase 1 2 (by decide),phase 1 3 (by decide),phase 1 4 (by decide),phase 1 5 (by decide),phase 2 3 (by decide),phase 2 4 (by decide),phase 2 5 (by decide),phase 3 4 (by decide),phase 3 5 (by decide),phase 4 5 (by decide)]
  let f := evaluation w
  have sgn : value f (basis 0) = -1 := basis_value w 0
  have he : seidel f=C := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [seidel,hd]
    · change (value f 0:ℂ) = _
      simp [value,hr 1 (by decide)]
    · change (value f 0:ℂ) = _
      simp [value,hr 2 (by decide)]
    · change (value f 0:ℂ) = _
      simp [value,hr 3 (by decide)]
    · change (value f 0:ℂ) = _
      simp [value,hr 4 (by decide)]
    · change (value f 0:ℂ) = _
      simp [value,hr 5 (by decide)]
    · change (value f 0:ℂ) = _
      have h := hh.apply 1 0
      rw [hr 1 (by decide)] at h
      simpa [value] using h
    · simp [seidel,hd]
    · change (value f (basis 1):ℂ) = _
      rw [show value f (basis 1)=_ from basis_value w 1]
      rfl
    · change (value f (basis 2):ℂ) = _
      rw [show value f (basis 2)=_ from basis_value w 2]
      rfl
    · change (value f (basis 3):ℂ) = _
      rw [show value f (basis 3)=_ from basis_value w 3]
      rfl
    · change (value f (basis 4):ℂ) = _
      rw [show value f (basis 4)=_ from basis_value w 4]
      rfl
    · change (value f 0:ℂ) = _
      have h := hh.apply 2 0
      rw [hr 2 (by decide)] at h
      simpa [value] using h
    · change (value f (-(basis 1)):ℂ) = _
      rw [neg_value,show value f (basis 1)=_ from basis_value w 1,Circle.coe_inv_eq_conj]
      exact hh.apply 2 1
    · simp [seidel,hd]
    · change (value f (basis 5):ℂ) = _
      rw [show value f (basis 5)=_ from basis_value w 5]
      rfl
    · change (value f (basis 6):ℂ) = _
      rw [show value f (basis 6)=_ from basis_value w 6]
      rfl
    · change (value f (basis 7):ℂ) = _
      rw [show value f (basis 7)=_ from basis_value w 7]
      rfl
    · change (value f 0:ℂ) = _
      have h := hh.apply 3 0
      rw [hr 3 (by decide)] at h
      simpa [value] using h
    · change (value f (-(basis 2)):ℂ) = _
      rw [neg_value,show value f (basis 2)=_ from basis_value w 2,Circle.coe_inv_eq_conj]
      exact hh.apply 3 1
    · change (value f (-(basis 5)):ℂ) = _
      rw [neg_value,show value f (basis 5)=_ from basis_value w 5,Circle.coe_inv_eq_conj]
      exact hh.apply 3 2
    · simp [seidel,hd]
    · change (value f (basis 8):ℂ) = _
      rw [show value f (basis 8)=_ from basis_value w 8]
      rfl
    · change (value f (basis 9):ℂ) = _
      rw [show value f (basis 9)=_ from basis_value w 9]
      rfl
    · change (value f 0:ℂ) = _
      have h := hh.apply 4 0
      rw [hr 4 (by decide)] at h
      simpa [value] using h
    · change (value f (-(basis 3)):ℂ) = _
      rw [neg_value,show value f (basis 3)=_ from basis_value w 3,Circle.coe_inv_eq_conj]
      exact hh.apply 4 1
    · change (value f (-(basis 6)):ℂ) = _
      rw [neg_value,show value f (basis 6)=_ from basis_value w 6,Circle.coe_inv_eq_conj]
      exact hh.apply 4 2
    · change (value f (-(basis 8)):ℂ) = _
      rw [neg_value,show value f (basis 8)=_ from basis_value w 8,Circle.coe_inv_eq_conj]
      exact hh.apply 4 3
    · simp [seidel,hd]
    · change (value f (basis 10):ℂ) = _
      rw [show value f (basis 10)=_ from basis_value w 10]
      rfl
    · change (value f 0:ℂ) = _
      have h := hh.apply 5 0
      rw [hr 5 (by decide)] at h
      simpa [value] using h
    · change (value f (-(basis 4)):ℂ) = _
      rw [neg_value,show value f (basis 4)=_ from basis_value w 4,Circle.coe_inv_eq_conj]
      exact hh.apply 5 1
    · change (value f (-(basis 7)):ℂ) = _
      rw [neg_value,show value f (basis 7)=_ from basis_value w 7,Circle.coe_inv_eq_conj]
      exact hh.apply 5 2
    · change (value f (-(basis 9)):ℂ) = _
      rw [neg_value,show value f (basis 9)=_ from basis_value w 9,Circle.coe_inv_eq_conj]
      exact hh.apply 5 3
    · change (value f (-(basis 10)):ℂ) = _
      rw [neg_value,show value f (basis 10)=_ from basis_value w 10,Circle.coe_inv_eq_conj]
      exact hh.apply 5 4
    · simp [seidel,hd]
  have result := negative_triangle f sgn (he.symm ▸ hc)
  simpa [he] using result
end ETF6
