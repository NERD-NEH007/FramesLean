import ETF6.Family
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace ETF6
open Matrix
/-- A negative triangle in every order-six Hermitian unit conference matrix. -/
theorem conference_triangle (C : Matrix (Fin 6) (Fin 6) ℂ) (hd : ∀ i,C i i=0)
    (hh : C.IsHermitian) (hn : ∀ i j, i≠j → Complex.normSq (C i j)=1)
    (hc : C*C=(5:ℂ) • 1) :
    ∃ i j k : Fin 6, i<j ∧ j<k ∧ C i j*C j k*C k i = -1 := by
  let z (i : Fin 6) := if i=0 then 1 else C 0 i
  let D := diagonal z
  let A := D*C*Dᴴ
  have hz (i) : Complex.normSq (z i)=1 := by
    by_cases h : i=0
    · simp [z,h]
    · simpa [z,h] using hn 0 i (Ne.symm h)
  have unit (i) : z i*(starRingEnd ℂ) (z i)=1 := by simp [Complex.mul_conj,hz]
  have dd : D*Dᴴ=1 := by
    rw [show D=diagonal z from rfl,diagonal_conjTranspose,diagonal_mul_diagonal]
    ext i j; by_cases h : i=j <;> simp [Matrix.one_apply,h,unit]
  have dd' : Dᴴ*D=1 := mul_eq_one_comm.mp dd
  have entry (i j) : A i j=z i*C i j*star (z j) := by simp [A,D,diagonal_conjTranspose]
  have ha : A.IsHermitian := by
    change (D*C*Dᴴ)ᴴ=D*C*Dᴴ
    simp [Matrix.conjTranspose_mul,hh.eq,Matrix.mul_assoc]
  have hA : A*A=(5:ℂ) • 1 := by
    change D*C*Dᴴ*(D*C*Dᴴ)=_
    calc _ = D*C*(Dᴴ*D)*C*Dᴴ := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [dd',Matrix.mul_one,Matrix.mul_assoc D C C,hc,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,dd]
  obtain ⟨i,j,k,hij,hjk,ht⟩ := normalized_triangle A
    (fun i => by simp [entry,hd]) ha (fun j hj => by rw [entry]; simpa [z,hj] using unit j)
    (fun i j h => by rw [entry,Complex.normSq_mul,Complex.normSq_mul,Complex.star_def,Complex.normSq_conj,hz,hz,hn _ _ h]; norm_num)
    hA
  refine ⟨i,j,k,hij,hjk,?_⟩
  have he : A i j*A j k*A k i=(z i*star (z i))*(z j*star (z j))*(z k*star (z k))*(C i j*C j k*C k i) := by
    simp only [entry]; ring
  simpa [unit] using he.symm.trans ht
end ETF6
