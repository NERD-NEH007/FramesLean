import TwoRow.Sphere
import FramesCeiling.Deletion
import Mathlib.Tactic.FinCases

/-! Bloch coordinates for complex columns, including columns of weight zero. -/
namespace TwoRow
noncomputable section
open Matrix CeilingProof FramesCeiling Finset

def spinX (s t : ℂ) : ℝ := 2 * (s * star t).re
def spinY (s t : ℂ) : ℝ := 2 * (s * star t).im
def spinZ (s t : ℂ) : ℝ := Complex.normSq s - Complex.normSq t
def wt (s t : ℂ) := Complex.normSq s + Complex.normSq t

structure Lifts (s t : ℂ) (a : ℝ) (p : Point) : Prop where
  weight : wt s t = a
  x : a * p.x = spinX s t
  y : a * p.y = spinY s t
  z : a * p.z = spinZ s t

theorem wt_nonneg (s t : ℂ) : 0 ≤ wt s t :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem spin_unit (s t : ℂ) :
    spinX s t ^ 2 + spinY s t ^ 2 + spinZ s t ^ 2 = wt s t ^ 2 := by
  simp only [spinX, spinY, spinZ, wt, Complex.star_def, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem sphere_of_column (s t : ℂ) : ∃ p, Lifts s t (wt s t) p := by
  have h := spin_unit s t
  by_cases hz : wt s t = 0
  · rw [hz] at h
    refine ⟨⟨0,0,1,by norm_num⟩, rfl, ?_, ?_, ?_⟩ <;>
      simp only [hz, zero_mul] <;> nlinarith [sq_nonneg (spinX s t), sq_nonneg (spinY s t),
        sq_nonneg (spinZ s t)]
  · refine ⟨⟨spinX s t / wt s t, spinY s t / wt s t, spinZ s t / wt s t, ?_⟩,
      rfl, mul_div_cancel₀ _ hz, mul_div_cancel₀ _ hz, mul_div_cancel₀ _ hz⟩
    field_simp
    exact h

def detSq (s t u v : ℂ) := Complex.normSq (s * v - t * u)

theorem Lifts.det {s t u v : ℂ} {a b : ℝ} {p q : Point}
    (h : Lifts s t a p) (g : Lifts u v b q) :
    2 * detSq s t u v = a * b * (1 - dot p q) := by
  have e : a * b * (1 - dot p q) =
      a * b - ((a * p.x) * (b * q.x) + (a * p.y) * (b * q.y) + (a * p.z) * (b * q.z)) := by
    unfold dot
    ring
  rw [e, h.x, g.x, h.y, g.y, h.z, g.z, ← h.weight, ← g.weight]
  simp only [spinX, spinY, spinZ, wt, detSq, Complex.star_def, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

variable {n : ℕ}
def Pairs (F : Mat 2 n) (m : ℝ) := ∀ i j : Fin n, i ≠ j →
  m ≤ detSq (F 0 i) (F 1 i) (F 0 j) (F 1 j)

theorem minor_det (F : Mat 2 n) (c : Fin 2 → Fin n) :
    minorSq F c = detSq (F 0 (c 0)) (F 1 (c 0)) (F 0 (c 1)) (F 1 (c 1)) := by
  rw [minorSq, Complex.sq_norm, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, id_eq, detSq, mul_comm (F 0 (c 1))]

theorem floor_iff_pairs (F : Mat 2 n) (m : ℝ) : Floor F m ↔ Pairs F m := by
  constructor
  · intro h i j hij
    let c : Fin 2 ↪ Fin n := ⟨![i,j], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [hij, hij.symm]⟩
    have hp := floor_injective h c
    rw [minor_det] at hp
    exact hp
  · intro h c
    rw [minor_det]
    exact h _ _ (c.injective.ne (by decide : (0 : Fin 2) ≠ 1))

structure Balanced (p : Fin n → Point) (w : Fin n → ℝ) : Prop where
  total : ∑ i, w i = 2
  x : ∑ i, w i * (p i).x = 0
  y : ∑ i, w i * (p i).y = 0
  z : ∑ i, w i * (p i).z = 0

theorem balance {F : Mat 2 n} {p : Fin n → Point} {w : Fin n → ℝ}
    (h : ∀ i, Lifts (F 0 i) (F 1 i) (w i) (p i)) (hf : F * Fᴴ = 1) :
    Balanced p w := by
  have row (a : Fin 2) : ∑ i, Complex.normSq (F a i) = 1 := by
    have h1 := congrArg (fun M : Mat 2 2 => (M a a).re) hf
    simpa [Matrix.mul_apply, Complex.star_def, Complex.mul_conj, Complex.re_sum] using h1
  have off : ∑ i, F 0 i * star (F 1 i) = 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M : Mat 2 2 => M 0 1) hf
  constructor
  · simp only [← fun i => (h i).weight, wt, Finset.sum_add_distrib, row]
    norm_num
  · simp only [fun i => (h i).x, spinX, ← Finset.mul_sum, ← Complex.re_sum, off]
    simp
  · simp only [fun i => (h i).y, spinY, ← Finset.mul_sum, ← Complex.im_sum, off]
    simp
  · simp only [fun i => (h i).z, spinZ, Finset.sum_sub_distrib, row, sub_self]

end
end TwoRow
