import Unbiased.Minor
import Mathlib.Tactic.FinCases

namespace Unbiased
open Matrix
abbrev Column := Fin 2 ⊕ Fin 2
noncomputable def squaredPair (H : Matrix (Fin 2) (Fin 2) ℂ) (a b : Column) : ℝ :=
  Complex.normSq ((pair H).submatrix id ![a,b]).det

set_option maxHeartbeats 1000000
theorem dimension_two (H : Matrix (Fin 2) (Fin 2) ℂ) (hu : H*Hᴴ=1)
    (hh : ∀ i j, Complex.normSq (H i j)=1/2) :
    (∀ a b, a≠b → 1/8 ≤ squaredPair H a b) ∧
    squaredPair H (.inl 0) (.inr 0)=1/8 := by
  have hdet := congrArg Matrix.det hu
  rw [Matrix.det_mul,Matrix.det_conjTranspose,Complex.star_def,Complex.mul_conj,Matrix.det_one] at hdet
  have hD : Complex.normSq H.det=1 := by exact_mod_cast hdet
  have hs : Complex.normSq scale=1/2 := by
    rw [scale,Complex.normSq_inv,Complex.normSq_ofReal,← sq,Real.sq_sqrt (by norm_num)]; norm_num
  let A : Matrix (Fin 2) Column ℂ := fun i j => Sum.elim (fun k => (1:Matrix (Fin 2) (Fin 2) ℂ) i k) (H i) j
  have eq (a b) : squaredPair H a b=(1/4)*Complex.normSq ((A.submatrix id ![a,b]).det) := by
    change Complex.normSq ((scale • A).submatrix id ![a,b]).det=_
    change Complex.normSq ((scale • A.submatrix id ![a,b]).det)=_
    rw [Matrix.det_smul,Complex.normSq_mul,map_pow,hs,Fintype.card_fin]
    norm_num
  have left (a b : Fin 2) (h : a≠b) : squaredPair H (.inl a) (.inl b)=1/4 := by
    rw [eq]
    rw [Matrix.det_fin_two]
    fin_cases a <;> fin_cases b
    · exact False.elim (h rfl)
    · change 1/4 * Complex.normSq (1*1-0*0)=1/4
      norm_num
    · change 1/4 * Complex.normSq (0*0-1*1)=1/4
      norm_num
    · exact False.elim (h rfl)
  have mixed (a b : Fin 2) : squaredPair H (.inl a) (.inr b)=1/8 := by
    rw [eq]
    rw [Matrix.det_fin_two]
    fin_cases a
    · change 1/4*Complex.normSq (1*H 1 b-H 0 b*0)=1/8
      norm_num [hh]
    · change 1/4*Complex.normSq (0*H 1 b-H 0 b*1)=1/8
      norm_num [hh]
  have swap (a b) : squaredPair H b a=squaredPair H a b := by
    rw [eq,eq]
    congr 1
    apply (Complex.normSq_neg _).symm.trans
    congr 1
    simp [Matrix.det_fin_two]
  have right : squaredPair H (.inr 0) (.inr 1)=1/4 := by
    rw [eq]
    have hA : A.submatrix id ![Sum.inr 0,Sum.inr 1] = H := by ext i j; fin_cases j <;> rfl
    rw [hA,hD,mul_one]
  refine ⟨?_,mixed _ _⟩
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b => rw [left _ _ (fun h => hab (congrArg Sum.inl h))]; norm_num
    | inr b => exact (mixed a b).ge
  | inr a =>
    cases b with
    | inl b => rw [swap,mixed]
    | inr b =>
      fin_cases a <;> fin_cases b
      · exact False.elim (hab rfl)
      · change 1/8 ≤ squaredPair H (.inr 0) (.inr 1)
        rw [right]; norm_num
      · change 1/8 ≤ squaredPair H (.inr 1) (.inr 0)
        rw [swap (.inr 0) (.inr 1),right]; norm_num
      · exact False.elim (hab rfl)
end Unbiased
