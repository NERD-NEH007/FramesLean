import Uniqueness.Collision
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
namespace Uniqueness
open Matrix Frames36
private theorem matching_perm (D : Matrix (Fin 5) (Fin 5) ℝ) (m : ℝ) (hm : 0 < m)
    (hsym : ∀ i j, D i j = D j i) (hdiag : ∀ i, D i i = 0) (hoff : ∀ i j, i ≠ j → m ≤ D i j)
    (v : Fin 5 → ℝ) (hv : D *ᵥ v = 0) (σ : Equiv.Perm (Fin 5))
    (h0 : 0 < v (σ 0)) (h1 : 0 < v (σ 1)) (h2 : v (σ 2) ≤ 0) (h3 : v (σ 3) ≤ 0) (h4 : v (σ 4) ≤ 0)
    (sum_eq : ∑ i, ∑ j, D i j = 24*m) (hdet : D.det=0) :
    ∀ i j k : Fin 5, j ≠ k → m < D (σ i) (σ j) → m < D (σ i) (σ k) → False := by
  have hsum : ∑ i, ∑ j, D i j = ∑ i, ∑ j, D (σ i) (σ j) := by
    calc ∑ i, ∑ j, D i j = ∑ i, ∑ j, D (σ i) j := (Equiv.sum_comp σ (fun i => ∑ j, D i j)).symm
      _ = ∑ i, ∑ j, D (σ i) (σ j) := by
        congr 1; ext i; exact (Equiv.sum_comp σ (fun j => D (σ i) j)).symm
  have row : ∀ i, ∑ j, D (σ i) (σ j) * v (σ j) = 0 := by
    intro i
    have h := congrFun hv (σ i)
    rw [Matrix.mulVec_apply_eq_sum] at h
    rw [Equiv.sum_comp σ (fun j => D (σ i) j * v j)]
    exact h
  have off : ∀ i j : Fin 5, i ≠ j → m ≤ D (σ i) (σ j) := fun i j h => hoff _ _ (σ.injective.ne h)
  have R0 := row 0
  have R1 := row 1
  have R2 := row 2
  have R3 := row 3
  have R4 := row 4
  have s10 := hsym (σ 1) (σ 0)
  have s20 := hsym (σ 2) (σ 0)
  have s21 := hsym (σ 2) (σ 1)
  have s30 := hsym (σ 3) (σ 0)
  have s31 := hsym (σ 3) (σ 1)
  have s32 := hsym (σ 3) (σ 2)
  have s40 := hsym (σ 4) (σ 0)
  have s41 := hsym (σ 4) (σ 1)
  have s42 := hsym (σ 4) (σ 2)
  have s43 := hsym (σ 4) (σ 3)
  rw [hsum] at sum_eq
  simp only [Fin.sum_univ_five, hdiag, zero_mul, zero_add, add_zero, s10, s20, s21, s30, s31, s32, s40, s41, s42,
    s43] at R0 R1 R2 R3 R4 sum_eq
  have core := same_side_floor m (D (σ 0) (σ 1)) (D (σ 0) (σ 2)) (D (σ 0) (σ 3)) (D (σ 0) (σ 4))
    (D (σ 1) (σ 2)) (D (σ 1) (σ 3)) (D (σ 1) (σ 4)) (D (σ 2) (σ 3)) (D (σ 2) (σ 4)) (D (σ 3) (σ 4))
    (v (σ 0)) (v (σ 1)) (-v (σ 2)) (-v (σ 3)) (-v (σ 4)) hm
    (off 0 1 (by decide)) (off 0 2 (by decide)) (off 0 3 (by decide)) (off 0 4 (by decide))
    (off 1 2 (by decide)) (off 1 3 (by decide)) (off 1 4 (by decide)) (off 2 3 (by decide))
    (off 2 4 (by decide)) (off 3 4 (by decide)) h0 h1 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have b01 := off 0 1 (by decide)
  have b02 := off 0 2 (by decide)
  have b03 := off 0 3 (by decide)
  have b04 := off 0 4 (by decide)
  have b12 := off 1 2 (by decide)
  have b13 := off 1 3 (by decide)
  have b14 := off 1 4 (by decide)
  have b23 := off 2 3 (by decide)
  have b24 := off 2 4 (by decide)
  have b34 := off 3 4 (by decide)
  have e02 : D (σ 0) (σ 2) = m := by linarith
  have e03 : D (σ 0) (σ 3) = m := by linarith
  have e04 : D (σ 0) (σ 4) = m := by linarith
  have e12 : D (σ 1) (σ 2) = m := by linarith
  have e13 : D (σ 1) (σ 3) = m := by linarith
  have e14 : D (σ 1) (σ 4) = m := by linarith
  let x := (D (σ 0) (σ 1)-m)/2
  have hx : 0≤x := by dsimp [x]; linarith
  let y := (D (σ 2) (σ 3)-m)/2
  have hy : 0≤y := by dsimp [y]; linarith
  let z := (D (σ 2) (σ 4)-m)/2
  have hz : 0≤z := by dsimp [z]; linarith
  let w := (D (σ 3) (σ 4)-m)/2
  have hw : 0≤w := by dsimp [w]; linarith
  have ht : x+y+z+w=m := by dsimp [x,y,z,w]; linarith
  have eqShape : D.submatrix σ σ = shape x y z w := by
    ext i j
    fin_cases i <;> fin_cases j
    · change D (σ 0) (σ 0) = 0
      exact hdiag _
    · change D (σ 0) (σ 1) = (x+y+z+w)+2*x
      rw [ht]
      dsimp [x]; ring
    · change D (σ 0) (σ 2) = (x+y+z+w)
      rw [ht]
      exact e02
    · change D (σ 0) (σ 3) = (x+y+z+w)
      rw [ht]
      exact e03
    · change D (σ 0) (σ 4) = (x+y+z+w)
      rw [ht]
      exact e04
    · change D (σ 1) (σ 0) = (x+y+z+w)+2*x
      rw [ht,s10]
      dsimp [x]; ring
    · change D (σ 1) (σ 1) = 0
      exact hdiag _
    · change D (σ 1) (σ 2) = (x+y+z+w)
      rw [ht]
      exact e12
    · change D (σ 1) (σ 3) = (x+y+z+w)
      rw [ht]
      exact e13
    · change D (σ 1) (σ 4) = (x+y+z+w)
      rw [ht]
      exact e14
    · change D (σ 2) (σ 0) = (x+y+z+w)
      rw [ht,s20]
      exact e02
    · change D (σ 2) (σ 1) = (x+y+z+w)
      rw [ht,s21]
      exact e12
    · change D (σ 2) (σ 2) = 0
      exact hdiag _
    · change D (σ 2) (σ 3) = (x+y+z+w)+2*y
      rw [ht]
      dsimp [y]; ring
    · change D (σ 2) (σ 4) = (x+y+z+w)+2*z
      rw [ht]
      dsimp [z]; ring
    · change D (σ 3) (σ 0) = (x+y+z+w)
      rw [ht,s30]
      exact e03
    · change D (σ 3) (σ 1) = (x+y+z+w)
      rw [ht,s31]
      exact e13
    · change D (σ 3) (σ 2) = (x+y+z+w)+2*y
      rw [ht,s32]
      dsimp [y]; ring
    · change D (σ 3) (σ 3) = 0
      exact hdiag _
    · change D (σ 3) (σ 4) = (x+y+z+w)+2*w
      rw [ht]
      dsimp [w]; ring
    · change D (σ 4) (σ 0) = (x+y+z+w)
      rw [ht,s40]
      exact e04
    · change D (σ 4) (σ 1) = (x+y+z+w)
      rw [ht,s41]
      exact e14
    · change D (σ 4) (σ 2) = (x+y+z+w)+2*z
      rw [ht,s42]
      dsimp [z]; ring
    · change D (σ 4) (σ 3) = (x+y+z+w)+2*w
      rw [ht,s43]
      dsimp [w]; ring
    · change D (σ 4) (σ 4) = 0
      exact hdiag _
  have detShape := Matrix.det_submatrix_equiv_self σ D
  rw [eqShape,hdet] at detShape
  obtain ⟨h₁,h₂,h₃⟩ := no_collision x y z w hx hy hz hw detShape
  have E23 : D (σ 2) (σ 3)=m ∨ D (σ 2) (σ 4)=m := by simpa [y,z,sub_eq_zero] using h₁
  have E34 : D (σ 2) (σ 4)=m ∨ D (σ 3) (σ 4)=m := by simpa [z,w,sub_eq_zero] using h₂
  have E24 : D (σ 3) (σ 4)=m ∨ D (σ 2) (σ 3)=m := by simpa [w,y,sub_eq_zero] using h₃
  intro i j k hjk ha hb
  fin_cases i <;> fin_cases j <;> fin_cases k
  · change m < D (σ 0) (σ 0) at ha
    change m < D (σ 0) (σ 0) at hb
    exact hjk rfl
  · change m < D (σ 0) (σ 0) at ha
    change m < D (σ 0) (σ 1) at hb
    linarith only [hm,hdiag (σ 0),ha]
  · change m < D (σ 0) (σ 0) at ha
    change m < D (σ 0) (σ 2) at hb
    linarith only [hm,hdiag (σ 0),ha]
  · change m < D (σ 0) (σ 0) at ha
    change m < D (σ 0) (σ 3) at hb
    linarith only [hm,hdiag (σ 0),ha]
  · change m < D (σ 0) (σ 0) at ha
    change m < D (σ 0) (σ 4) at hb
    linarith only [hm,hdiag (σ 0),ha]
  · change m < D (σ 0) (σ 1) at ha
    change m < D (σ 0) (σ 0) at hb
    linarith only [hm,hdiag (σ 0),hb]
  · change m < D (σ 0) (σ 1) at ha
    change m < D (σ 0) (σ 1) at hb
    exact hjk rfl
  · change m < D (σ 0) (σ 1) at ha
    change m < D (σ 0) (σ 2) at hb
    exact (ne_of_gt hb) e02
  · change m < D (σ 0) (σ 1) at ha
    change m < D (σ 0) (σ 3) at hb
    exact (ne_of_gt hb) e03
  · change m < D (σ 0) (σ 1) at ha
    change m < D (σ 0) (σ 4) at hb
    exact (ne_of_gt hb) e04
  · change m < D (σ 0) (σ 2) at ha
    change m < D (σ 0) (σ 0) at hb
    linarith only [hm,hdiag (σ 0),hb]
  · change m < D (σ 0) (σ 2) at ha
    change m < D (σ 0) (σ 1) at hb
    exact (ne_of_gt ha) e02
  · change m < D (σ 0) (σ 2) at ha
    change m < D (σ 0) (σ 2) at hb
    exact hjk rfl
  · change m < D (σ 0) (σ 2) at ha
    change m < D (σ 0) (σ 3) at hb
    exact (ne_of_gt ha) e02
  · change m < D (σ 0) (σ 2) at ha
    change m < D (σ 0) (σ 4) at hb
    exact (ne_of_gt ha) e02
  · change m < D (σ 0) (σ 3) at ha
    change m < D (σ 0) (σ 0) at hb
    linarith only [hm,hdiag (σ 0),hb]
  · change m < D (σ 0) (σ 3) at ha
    change m < D (σ 0) (σ 1) at hb
    exact (ne_of_gt ha) e03
  · change m < D (σ 0) (σ 3) at ha
    change m < D (σ 0) (σ 2) at hb
    exact (ne_of_gt ha) e03
  · change m < D (σ 0) (σ 3) at ha
    change m < D (σ 0) (σ 3) at hb
    exact hjk rfl
  · change m < D (σ 0) (σ 3) at ha
    change m < D (σ 0) (σ 4) at hb
    exact (ne_of_gt ha) e03
  · change m < D (σ 0) (σ 4) at ha
    change m < D (σ 0) (σ 0) at hb
    linarith only [hm,hdiag (σ 0),hb]
  · change m < D (σ 0) (σ 4) at ha
    change m < D (σ 0) (σ 1) at hb
    exact (ne_of_gt ha) e04
  · change m < D (σ 0) (σ 4) at ha
    change m < D (σ 0) (σ 2) at hb
    exact (ne_of_gt ha) e04
  · change m < D (σ 0) (σ 4) at ha
    change m < D (σ 0) (σ 3) at hb
    exact (ne_of_gt ha) e04
  · change m < D (σ 0) (σ 4) at ha
    change m < D (σ 0) (σ 4) at hb
    exact hjk rfl
  · change m < D (σ 1) (σ 0) at ha
    change m < D (σ 1) (σ 0) at hb
    exact hjk rfl
  · change m < D (σ 1) (σ 0) at ha
    change m < D (σ 1) (σ 1) at hb
    linarith only [hm,hdiag (σ 1),hb]
  · change m < D (σ 1) (σ 0) at ha
    change m < D (σ 1) (σ 2) at hb
    exact (ne_of_gt hb) e12
  · change m < D (σ 1) (σ 0) at ha
    change m < D (σ 1) (σ 3) at hb
    exact (ne_of_gt hb) e13
  · change m < D (σ 1) (σ 0) at ha
    change m < D (σ 1) (σ 4) at hb
    exact (ne_of_gt hb) e14
  · change m < D (σ 1) (σ 1) at ha
    change m < D (σ 1) (σ 0) at hb
    linarith only [hm,hdiag (σ 1),ha]
  · change m < D (σ 1) (σ 1) at ha
    change m < D (σ 1) (σ 1) at hb
    exact hjk rfl
  · change m < D (σ 1) (σ 1) at ha
    change m < D (σ 1) (σ 2) at hb
    linarith only [hm,hdiag (σ 1),ha]
  · change m < D (σ 1) (σ 1) at ha
    change m < D (σ 1) (σ 3) at hb
    linarith only [hm,hdiag (σ 1),ha]
  · change m < D (σ 1) (σ 1) at ha
    change m < D (σ 1) (σ 4) at hb
    linarith only [hm,hdiag (σ 1),ha]
  · change m < D (σ 1) (σ 2) at ha
    change m < D (σ 1) (σ 0) at hb
    exact (ne_of_gt ha) e12
  · change m < D (σ 1) (σ 2) at ha
    change m < D (σ 1) (σ 1) at hb
    linarith only [hm,hdiag (σ 1),hb]
  · change m < D (σ 1) (σ 2) at ha
    change m < D (σ 1) (σ 2) at hb
    exact hjk rfl
  · change m < D (σ 1) (σ 2) at ha
    change m < D (σ 1) (σ 3) at hb
    exact (ne_of_gt ha) e12
  · change m < D (σ 1) (σ 2) at ha
    change m < D (σ 1) (σ 4) at hb
    exact (ne_of_gt ha) e12
  · change m < D (σ 1) (σ 3) at ha
    change m < D (σ 1) (σ 0) at hb
    exact (ne_of_gt ha) e13
  · change m < D (σ 1) (σ 3) at ha
    change m < D (σ 1) (σ 1) at hb
    linarith only [hm,hdiag (σ 1),hb]
  · change m < D (σ 1) (σ 3) at ha
    change m < D (σ 1) (σ 2) at hb
    exact (ne_of_gt ha) e13
  · change m < D (σ 1) (σ 3) at ha
    change m < D (σ 1) (σ 3) at hb
    exact hjk rfl
  · change m < D (σ 1) (σ 3) at ha
    change m < D (σ 1) (σ 4) at hb
    exact (ne_of_gt ha) e13
  · change m < D (σ 1) (σ 4) at ha
    change m < D (σ 1) (σ 0) at hb
    exact (ne_of_gt ha) e14
  · change m < D (σ 1) (σ 4) at ha
    change m < D (σ 1) (σ 1) at hb
    linarith only [hm,hdiag (σ 1),hb]
  · change m < D (σ 1) (σ 4) at ha
    change m < D (σ 1) (σ 2) at hb
    exact (ne_of_gt ha) e14
  · change m < D (σ 1) (σ 4) at ha
    change m < D (σ 1) (σ 3) at hb
    exact (ne_of_gt ha) e14
  · change m < D (σ 1) (σ 4) at ha
    change m < D (σ 1) (σ 4) at hb
    exact hjk rfl
  · change m < D (σ 2) (σ 0) at ha
    change m < D (σ 2) (σ 0) at hb
    exact hjk rfl
  · change m < D (σ 2) (σ 0) at ha
    change m < D (σ 2) (σ 1) at hb
    exact (ne_of_gt (show m < D (σ 0) (σ 2) by rw [← s20]; exact ha)) e02
  · change m < D (σ 2) (σ 0) at ha
    change m < D (σ 2) (σ 2) at hb
    linarith only [hm,hdiag (σ 2),hb]
  · change m < D (σ 2) (σ 0) at ha
    change m < D (σ 2) (σ 3) at hb
    exact (ne_of_gt (show m < D (σ 0) (σ 2) by rw [← s20]; exact ha)) e02
  · change m < D (σ 2) (σ 0) at ha
    change m < D (σ 2) (σ 4) at hb
    exact (ne_of_gt (show m < D (σ 0) (σ 2) by rw [← s20]; exact ha)) e02
  · change m < D (σ 2) (σ 1) at ha
    change m < D (σ 2) (σ 0) at hb
    exact (ne_of_gt (show m < D (σ 1) (σ 2) by rw [← s21]; exact ha)) e12
  · change m < D (σ 2) (σ 1) at ha
    change m < D (σ 2) (σ 1) at hb
    exact hjk rfl
  · change m < D (σ 2) (σ 1) at ha
    change m < D (σ 2) (σ 2) at hb
    linarith only [hm,hdiag (σ 2),hb]
  · change m < D (σ 2) (σ 1) at ha
    change m < D (σ 2) (σ 3) at hb
    exact (ne_of_gt (show m < D (σ 1) (σ 2) by rw [← s21]; exact ha)) e12
  · change m < D (σ 2) (σ 1) at ha
    change m < D (σ 2) (σ 4) at hb
    exact (ne_of_gt (show m < D (σ 1) (σ 2) by rw [← s21]; exact ha)) e12
  · change m < D (σ 2) (σ 2) at ha
    change m < D (σ 2) (σ 0) at hb
    linarith only [hm,hdiag (σ 2),ha]
  · change m < D (σ 2) (σ 2) at ha
    change m < D (σ 2) (σ 1) at hb
    linarith only [hm,hdiag (σ 2),ha]
  · change m < D (σ 2) (σ 2) at ha
    change m < D (σ 2) (σ 2) at hb
    exact hjk rfl
  · change m < D (σ 2) (σ 2) at ha
    change m < D (σ 2) (σ 3) at hb
    linarith only [hm,hdiag (σ 2),ha]
  · change m < D (σ 2) (σ 2) at ha
    change m < D (σ 2) (σ 4) at hb
    linarith only [hm,hdiag (σ 2),ha]
  · change m < D (σ 2) (σ 3) at ha
    change m < D (σ 2) (σ 0) at hb
    exact (ne_of_gt (show m < D (σ 0) (σ 2) by rw [← s20]; exact hb)) e02
  · change m < D (σ 2) (σ 3) at ha
    change m < D (σ 2) (σ 1) at hb
    exact (ne_of_gt (show m < D (σ 1) (σ 2) by rw [← s21]; exact hb)) e12
  · change m < D (σ 2) (σ 3) at ha
    change m < D (σ 2) (σ 2) at hb
    linarith only [hm,hdiag (σ 2),hb]
  · change m < D (σ 2) (σ 3) at ha
    change m < D (σ 2) (σ 3) at hb
    exact hjk rfl
  · change m < D (σ 2) (σ 3) at ha
    change m < D (σ 2) (σ 4) at hb
    rcases E23 with h | h
    · exact (ne_of_gt ha) h
    · exact (ne_of_gt hb) h
  · change m < D (σ 2) (σ 4) at ha
    change m < D (σ 2) (σ 0) at hb
    exact (ne_of_gt (show m < D (σ 0) (σ 2) by rw [← s20]; exact hb)) e02
  · change m < D (σ 2) (σ 4) at ha
    change m < D (σ 2) (σ 1) at hb
    exact (ne_of_gt (show m < D (σ 1) (σ 2) by rw [← s21]; exact hb)) e12
  · change m < D (σ 2) (σ 4) at ha
    change m < D (σ 2) (σ 2) at hb
    linarith only [hm,hdiag (σ 2),hb]
  · change m < D (σ 2) (σ 4) at ha
    change m < D (σ 2) (σ 3) at hb
    rcases E23 with h | h
    · exact (ne_of_gt hb) h
    · exact (ne_of_gt ha) h
  · change m < D (σ 2) (σ 4) at ha
    change m < D (σ 2) (σ 4) at hb
    exact hjk rfl
  · change m < D (σ 3) (σ 0) at ha
    change m < D (σ 3) (σ 0) at hb
    exact hjk rfl
  · change m < D (σ 3) (σ 0) at ha
    change m < D (σ 3) (σ 1) at hb
    exact (ne_of_gt (show m < D (σ 0) (σ 3) by rw [← s30]; exact ha)) e03
  · change m < D (σ 3) (σ 0) at ha
    change m < D (σ 3) (σ 2) at hb
    exact (ne_of_gt (show m < D (σ 0) (σ 3) by rw [← s30]; exact ha)) e03
  · change m < D (σ 3) (σ 0) at ha
    change m < D (σ 3) (σ 3) at hb
    linarith only [hm,hdiag (σ 3),hb]
  · change m < D (σ 3) (σ 0) at ha
    change m < D (σ 3) (σ 4) at hb
    exact (ne_of_gt (show m < D (σ 0) (σ 3) by rw [← s30]; exact ha)) e03
  · change m < D (σ 3) (σ 1) at ha
    change m < D (σ 3) (σ 0) at hb
    exact (ne_of_gt (show m < D (σ 1) (σ 3) by rw [← s31]; exact ha)) e13
  · change m < D (σ 3) (σ 1) at ha
    change m < D (σ 3) (σ 1) at hb
    exact hjk rfl
  · change m < D (σ 3) (σ 1) at ha
    change m < D (σ 3) (σ 2) at hb
    exact (ne_of_gt (show m < D (σ 1) (σ 3) by rw [← s31]; exact ha)) e13
  · change m < D (σ 3) (σ 1) at ha
    change m < D (σ 3) (σ 3) at hb
    linarith only [hm,hdiag (σ 3),hb]
  · change m < D (σ 3) (σ 1) at ha
    change m < D (σ 3) (σ 4) at hb
    exact (ne_of_gt (show m < D (σ 1) (σ 3) by rw [← s31]; exact ha)) e13
  · change m < D (σ 3) (σ 2) at ha
    change m < D (σ 3) (σ 0) at hb
    exact (ne_of_gt (show m < D (σ 0) (σ 3) by rw [← s30]; exact hb)) e03
  · change m < D (σ 3) (σ 2) at ha
    change m < D (σ 3) (σ 1) at hb
    exact (ne_of_gt (show m < D (σ 1) (σ 3) by rw [← s31]; exact hb)) e13
  · change m < D (σ 3) (σ 2) at ha
    change m < D (σ 3) (σ 2) at hb
    exact hjk rfl
  · change m < D (σ 3) (σ 2) at ha
    change m < D (σ 3) (σ 3) at hb
    linarith only [hm,hdiag (σ 3),hb]
  · change m < D (σ 3) (σ 2) at ha
    change m < D (σ 3) (σ 4) at hb
    rcases E24 with h | h
    · exact (ne_of_gt hb) h
    · exact (ne_of_gt (show m < D (σ 2) (σ 3) by rw [← s32]; exact ha)) h
  · change m < D (σ 3) (σ 3) at ha
    change m < D (σ 3) (σ 0) at hb
    linarith only [hm,hdiag (σ 3),ha]
  · change m < D (σ 3) (σ 3) at ha
    change m < D (σ 3) (σ 1) at hb
    linarith only [hm,hdiag (σ 3),ha]
  · change m < D (σ 3) (σ 3) at ha
    change m < D (σ 3) (σ 2) at hb
    linarith only [hm,hdiag (σ 3),ha]
  · change m < D (σ 3) (σ 3) at ha
    change m < D (σ 3) (σ 3) at hb
    exact hjk rfl
  · change m < D (σ 3) (σ 3) at ha
    change m < D (σ 3) (σ 4) at hb
    linarith only [hm,hdiag (σ 3),ha]
  · change m < D (σ 3) (σ 4) at ha
    change m < D (σ 3) (σ 0) at hb
    exact (ne_of_gt (show m < D (σ 0) (σ 3) by rw [← s30]; exact hb)) e03
  · change m < D (σ 3) (σ 4) at ha
    change m < D (σ 3) (σ 1) at hb
    exact (ne_of_gt (show m < D (σ 1) (σ 3) by rw [← s31]; exact hb)) e13
  · change m < D (σ 3) (σ 4) at ha
    change m < D (σ 3) (σ 2) at hb
    rcases E24 with h | h
    · exact (ne_of_gt ha) h
    · exact (ne_of_gt (show m < D (σ 2) (σ 3) by rw [← s32]; exact hb)) h
  · change m < D (σ 3) (σ 4) at ha
    change m < D (σ 3) (σ 3) at hb
    linarith only [hm,hdiag (σ 3),hb]
  · change m < D (σ 3) (σ 4) at ha
    change m < D (σ 3) (σ 4) at hb
    exact hjk rfl
  · change m < D (σ 4) (σ 0) at ha
    change m < D (σ 4) (σ 0) at hb
    exact hjk rfl
  · change m < D (σ 4) (σ 0) at ha
    change m < D (σ 4) (σ 1) at hb
    exact (ne_of_gt (show m < D (σ 0) (σ 4) by rw [← s40]; exact ha)) e04
  · change m < D (σ 4) (σ 0) at ha
    change m < D (σ 4) (σ 2) at hb
    exact (ne_of_gt (show m < D (σ 0) (σ 4) by rw [← s40]; exact ha)) e04
  · change m < D (σ 4) (σ 0) at ha
    change m < D (σ 4) (σ 3) at hb
    exact (ne_of_gt (show m < D (σ 0) (σ 4) by rw [← s40]; exact ha)) e04
  · change m < D (σ 4) (σ 0) at ha
    change m < D (σ 4) (σ 4) at hb
    linarith only [hm,hdiag (σ 4),hb]
  · change m < D (σ 4) (σ 1) at ha
    change m < D (σ 4) (σ 0) at hb
    exact (ne_of_gt (show m < D (σ 1) (σ 4) by rw [← s41]; exact ha)) e14
  · change m < D (σ 4) (σ 1) at ha
    change m < D (σ 4) (σ 1) at hb
    exact hjk rfl
  · change m < D (σ 4) (σ 1) at ha
    change m < D (σ 4) (σ 2) at hb
    exact (ne_of_gt (show m < D (σ 1) (σ 4) by rw [← s41]; exact ha)) e14
  · change m < D (σ 4) (σ 1) at ha
    change m < D (σ 4) (σ 3) at hb
    exact (ne_of_gt (show m < D (σ 1) (σ 4) by rw [← s41]; exact ha)) e14
  · change m < D (σ 4) (σ 1) at ha
    change m < D (σ 4) (σ 4) at hb
    linarith only [hm,hdiag (σ 4),hb]
  · change m < D (σ 4) (σ 2) at ha
    change m < D (σ 4) (σ 0) at hb
    exact (ne_of_gt (show m < D (σ 0) (σ 4) by rw [← s40]; exact hb)) e04
  · change m < D (σ 4) (σ 2) at ha
    change m < D (σ 4) (σ 1) at hb
    exact (ne_of_gt (show m < D (σ 1) (σ 4) by rw [← s41]; exact hb)) e14
  · change m < D (σ 4) (σ 2) at ha
    change m < D (σ 4) (σ 2) at hb
    exact hjk rfl
  · change m < D (σ 4) (σ 2) at ha
    change m < D (σ 4) (σ 3) at hb
    rcases E34 with h | h
    · exact (ne_of_gt (show m < D (σ 2) (σ 4) by rw [← s42]; exact ha)) h
    · exact (ne_of_gt (show m < D (σ 3) (σ 4) by rw [← s43]; exact hb)) h
  · change m < D (σ 4) (σ 2) at ha
    change m < D (σ 4) (σ 4) at hb
    linarith only [hm,hdiag (σ 4),hb]
  · change m < D (σ 4) (σ 3) at ha
    change m < D (σ 4) (σ 0) at hb
    exact (ne_of_gt (show m < D (σ 0) (σ 4) by rw [← s40]; exact hb)) e04
  · change m < D (σ 4) (σ 3) at ha
    change m < D (σ 4) (σ 1) at hb
    exact (ne_of_gt (show m < D (σ 1) (σ 4) by rw [← s41]; exact hb)) e14
  · change m < D (σ 4) (σ 3) at ha
    change m < D (σ 4) (σ 2) at hb
    rcases E34 with h | h
    · exact (ne_of_gt (show m < D (σ 2) (σ 4) by rw [← s42]; exact hb)) h
    · exact (ne_of_gt (show m < D (σ 3) (σ 4) by rw [← s43]; exact ha)) h
  · change m < D (σ 4) (σ 3) at ha
    change m < D (σ 4) (σ 3) at hb
    exact hjk rfl
  · change m < D (σ 4) (σ 3) at ha
    change m < D (σ 4) (σ 4) at hb
    linarith only [hm,hdiag (σ 4),hb]
  · change m < D (σ 4) (σ 4) at ha
    change m < D (σ 4) (σ 0) at hb
    linarith only [hm,hdiag (σ 4),ha]
  · change m < D (σ 4) (σ 4) at ha
    change m < D (σ 4) (σ 1) at hb
    linarith only [hm,hdiag (σ 4),ha]
  · change m < D (σ 4) (σ 4) at ha
    change m < D (σ 4) (σ 2) at hb
    linarith only [hm,hdiag (σ 4),ha]
  · change m < D (σ 4) (σ 4) at ha
    change m < D (σ 4) (σ 3) at hb
    linarith only [hm,hdiag (σ 4),ha]
  · change m < D (σ 4) (σ 4) at ha
    change m < D (σ 4) (σ 4) at hb
    exact hjk rfl

theorem five_point_matching (D : Matrix (Fin 5) (Fin 5) ℝ) (m : ℝ) (hm : 0 < m)
    (hsym : ∀ i j, D i j = D j i) (hdiag : ∀ i, D i i = 0) (hoff : ∀ i j, i ≠ j → m ≤ D i j)
    (hdet : D.det = 0) (hs : ∑ i, ∑ j, D i j = 24*m) :
    ∀ i j k : Fin 5, j ≠ k → ¬(m < D i j ∧ m < D i k) := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hnv : D *ᵥ (-v) = 0 := by rw [Matrix.mulVec_neg, hv, neg_zero]
  have key : ∀ w : Fin 5 → ℝ, D *ᵥ w = 0 → ∀ p q, p ≠ q → 0 < w p → 0 < w q →
      (∀ j, j ≠ p → j ≠ q → w j ≤ 0) → ∀ i j k : Fin 5, j ≠ k → ¬(m < D i j ∧ m < D i k) := by
    intro w hw p q hpq hp hq hrest
    let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 p * Equiv.swap 1 (Equiv.swap 0 p q)
    have hq0 : Equiv.swap 0 p q ≠ 0 := by
      intro h
      have h' : Equiv.swap 0 p q = Equiv.swap 0 p p := by rw [h, Equiv.swap_apply_right]
      exact hpq ((Equiv.swap 0 p).injective h').symm
    have e0 : σ 0 = p := by
      simp only [σ, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hq0), Equiv.swap_apply_left]
    have e1 : σ 1 = q := by
      simp only [σ, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_self]
    have hk : ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → w (σ k) ≤ 0 := fun k h0 h1 =>
      hrest _ (by rw [← e0]; exact σ.injective.ne h0) (by rw [← e1]; exact σ.injective.ne h1)
    have hh := matching_perm D m hm hsym hdiag hoff w hw σ (by rw [e0]; exact hp) (by rw [e1]; exact hq)
      (hk 2 (by decide) (by decide)) (hk 3 (by decide) (by decide)) (hk 4 (by decide) (by decide)) hs hdet
    intro i j k hjk hp
    simpa using hh (σ.symm i) (σ.symm j) (σ.symm k) (σ.symm.injective.ne hjk) (by simpa using hp.1) (by simpa using hp.2)
  obtain ⟨p, q, hpq, hp, hq⟩ := kernel_two_pos D m hm hdiag hoff v hv hv0
  obtain ⟨r, s, hrs, hr, hsg⟩ := kernel_two_pos D m hm hdiag hoff (-v) hnv (neg_ne_zero.2 hv0)
  by_cases hA : ∀ j, j ≠ p → j ≠ q → v j ≤ 0
  · exact key v hv p q hpq hp hq hA
  by_cases hB : ∀ j, j ≠ r → j ≠ s → (-v) j ≤ 0
  · exact key (-v) hnv r s hrs hr hsg hB
  exfalso
  simp only [not_forall, not_le] at hA hB
  obtain ⟨u, hup, huq, hu⟩ := hA
  obtain ⟨t, htr, hts, ht⟩ := hB
  have cP : 2 < (Finset.univ.filter (fun j => 0 < v j)).card :=
    Finset.two_lt_card.2 ⟨p, by simp [hp], q, by simp [hq], u, by simp [hu], hpq, Ne.symm hup, Ne.symm huq⟩
  have cN : 2 < (Finset.univ.filter (fun j => 0 < (-v) j)).card :=
    Finset.two_lt_card.2 ⟨r, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hr,
      s, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hsg,
      t, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ht, hrs, Ne.symm htr, Ne.symm hts⟩
  have sub : Finset.univ.filter (fun j => 0 < (-v) j) ⊆ Finset.univ.filter (fun j => ¬ 0 < v j) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply] at hj ⊢
    linarith
  have tot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5))) (fun j => 0 < v j)
  have le := Finset.card_le_card sub
  rw [Finset.card_univ, Fintype.card_fin] at tot
  omega

end Uniqueness
