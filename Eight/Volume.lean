import TwoRow.Bloch
import Mathlib.Tactic.LinearCombination

/-! A mixed four-volume formula in real coordinates for Hermitian two-by-two matrices. -/
namespace Eight
noncomputable section
open Matrix

abbrev V := Fin 4 → ℝ
def B (x y : V) := x 0*y 0 - x 1*y 1 - x 2*y 2 - x 3*y 3
def D (x y : V) := 2 * B x y

theorem B_comm (p q : V) : B p q = B q p := by unfold B; ring
theorem D_comm (p q : V) : D p q = D q p := by unfold D; rw [B_comm]

def vol (p q r s : V) := (Matrix.of ![p,q,r,s]).det

def gram4 (a b c d e f g h i j k l m n o p : ℝ) : ℝ :=
  a*(f*(k*p-l*o) - g*(j*p-l*n) + h*(j*o-k*n)) -
  b*(e*(k*p-l*o) - g*(i*p-l*m) + h*(i*o-k*m)) +
  c*(e*(j*p-l*n) - f*(i*p-l*m) + h*(i*n-j*m)) -
  d*(e*(j*o-k*n) - f*(i*o-k*m) + g*(i*n-j*m))

theorem expand4 (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det = gram4 (A 0 0) (A 0 1) (A 0 2) (A 0 3)
      (A 1 0) (A 1 1) (A 1 2) (A 1 3)
      (A 2 0) (A 2 1) (A 2 2) (A 2 3)
      (A 3 0) (A 3 1) (A 3 2) (A 3 3) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, gram4, Fin.succAbove]
  ring

theorem mixed (p q r s a b c d : V) :
    gram4 (B p a) (B p b) (B p c) (B p d)
      (B q a) (B q b) (B q c) (B q d)
      (B r a) (B r b) (B r c) (B r d)
      (B s a) (B s b) (B s c) (B s d) = -vol p q r s * vol a b c d := by
  let I := Matrix.diagonal (![1,-1,-1,-1] : V)
  let X : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![p,q,r,s]
  let Y : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![a,b,c,d]
  have hI : I.det = -1 := by
    simp [I, Matrix.det_diagonal, Fin.prod_univ_succ]
  have e (i j : Fin 4) : (X * I * Yᵀ) i j = B (X i) (Y j) := by
    simp [Matrix.mul_apply, I, Matrix.diagonal_apply, B, Fin.sum_univ_succ]
    ring
  have h := expand4 (X * I * Yᵀ)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hI] at h
  simp only [e] at h
  rw [mul_neg_one] at h
  exact h.symm

def heightAt (p q r x : V) := 4*vol p q r x

theorem triangle_identity {p q r : V} (pp : D p p = 0) (qq : D q q = 0) (rr : D r r = 0)
    (pq : D p q = 1) (pr : D p r = 1) (qr : D q r = 1) (x y : V) :
    heightAt p q r x * heightAt p q r y =
      (D x p + D x q + D x r)*(D y p + D y q + D y r) -
        2*(D x p*D y p + D x q*D y q + D x r*D y r) - 2*D x y := by
  have h := mixed p q r x p q r y
  have e (a b : V) : B a b = D a b / 2 := by unfold D; ring
  simp only [e, pp,qq,rr,pq,pr,qr,D_comm q p,D_comm r p,D_comm r q,
    D_comm p y,D_comm q y,D_comm r y] at h
  unfold gram4 at h
  unfold heightAt
  linear_combination 16*h

end
end Eight
