import Eight.Side
import Eight.Symmetry

/-! An ordered square of an eight-cycle of contacts, allowing additional contacts. -/
namespace Eight
noncomputable section

structure Cycle (p : Fin 8 → V) (a b c d e f g h u v w z : ℝ) : Prop where
  la : 0 ≤ a
  lb : 0 ≤ b
  lc : 0 ≤ c
  ld : 0 ≤ d
  le : 0 ≤ e
  lf : 0 ≤ f
  lg : 0 ≤ g
  lh : 0 ≤ h
  lu : 1 ≤ u
  lv : 1 ≤ v
  lw : 1 ≤ w
  lz : 1 ≤ z
  d00 : D (p 0) (p 0) = 0
  d01 : D (p 0) (p 1) = 1
  d02 : D (p 0) (p 2) = 1
  d03 : D (p 0) (p 3) = (1+a)
  d04 : D (p 0) (p 4) = u
  d05 : D (p 0) (p 5) = (1+f)
  d06 : D (p 0) (p 6) = 1
  d07 : D (p 0) (p 7) = 1
  d11 : D (p 1) (p 1) = 0
  d12 : D (p 1) (p 2) = 1
  d13 : D (p 1) (p 3) = 1
  d14 : D (p 1) (p 4) = (1+b)
  d15 : D (p 1) (p 5) = v
  d16 : D (p 1) (p 6) = (1+g)
  d17 : D (p 1) (p 7) = 1
  d22 : D (p 2) (p 2) = 0
  d23 : D (p 2) (p 3) = 1
  d24 : D (p 2) (p 4) = 1
  d25 : D (p 2) (p 5) = (1+c)
  d26 : D (p 2) (p 6) = w
  d27 : D (p 2) (p 7) = (1+h)
  d33 : D (p 3) (p 3) = 0
  d34 : D (p 3) (p 4) = 1
  d35 : D (p 3) (p 5) = 1
  d36 : D (p 3) (p 6) = (1+d)
  d37 : D (p 3) (p 7) = z
  d44 : D (p 4) (p 4) = 0
  d45 : D (p 4) (p 5) = 1
  d46 : D (p 4) (p 6) = 1
  d47 : D (p 4) (p 7) = (1+e)
  d55 : D (p 5) (p 5) = 0
  d56 : D (p 5) (p 6) = 1
  d57 : D (p 5) (p 7) = 1
  d66 : D (p 6) (p 6) = 0
  d67 : D (p 6) (p 7) = 1
  d77 : D (p 7) (p 7) = 0

namespace Cycle
variable {p : Fin 8 → V} {a b c d e f g h u v w z : ℝ}

def turn (p : Fin 8 → V) : Fin 8 → V := ![p 1,p 2,p 3,p 4,p 5,p 6,p 7,p 0]

theorem shift (H : Cycle p a b c d e f g h u v w z) :
    Cycle (turn p) b c d e f g h a v w z u := by
  exact ⟨H.lb, H.lc, H.ld, H.le, H.lf, H.lg, H.lh, H.la, H.lv, H.lw, H.lz, H.lu,
    H.d11, H.d12, H.d13, H.d14, H.d15, 
    H.d16, H.d17, (D_comm (p 1) (p 0)).trans H.d01, H.d22, H.d23, 
    H.d24, H.d25, H.d26, H.d27, (D_comm (p 2) (p 0)).trans H.d02, 
    H.d33, H.d34, H.d35, H.d36, H.d37, 
    (D_comm (p 3) (p 0)).trans H.d03, H.d44, H.d45, H.d46, H.d47, 
    (D_comm (p 4) (p 0)).trans H.d04, H.d55, H.d56, H.d57, (D_comm (p 5) (p 0)).trans H.d05, 
    H.d66, H.d67, (D_comm (p 6) (p 0)).trans H.d06, H.d77, (D_comm (p 7) (p 0)).trans H.d07, 
    H.d00⟩

theorem opposite (H : Cycle p a b c d e f g h u v w z) : u*w ≤ 4 := by
  have e := mixed (p 0) (p 4) (p 2) (p 6) (p 0) (p 4) (p 2) (p 6)
  have op (x y : V) : B x y = D x y / 2 := by unfold D; ring
  simp only [op, D_comm (p 4) (p 0), D_comm (p 4) (p 2), D_comm (p 2) (p 0),
    D_comm (p 6) (p 0), D_comm (p 6) (p 2), D_comm (p 6) (p 4),
    H.d00,H.d22,H.d44,H.d66,H.d02,H.d04,H.d06,H.d24,H.d26,H.d46] at e
  unfold gram4 at e
  have hp : 0 < u*w := mul_pos (by linarith [H.lu]) (by linarith [H.lw])
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [e, sq_nonneg (vol (p 0) (p 4) (p 2) (p 6))]

theorem upper (H : Cycle p a b c d e f g h u v w z) : u ≤ 4 := by
  linarith only [H.opposite, mul_le_mul_of_nonneg_left H.lw (show 0 ≤ u by linarith [H.lu])]

set_option maxHeartbeats 1000000 in
theorem section0 (H : Cycle p a b c d e f g h u v w z) : Section a b g d u w := by
  let f := heightAt (p 1) (p 2) (p 3)
  refine ⟨H.la,H.lb,H.lu,H.lw, f (p 0), f (p 4), f (p 6), ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    unfold f
    simp only [pow_two, triangle_identity H.d11 H.d22 H.d33 H.d12 H.d13 H.d23,
      D_comm (p 4) (p 1), D_comm (p 4) (p 2), D_comm (p 4) (p 3),
      D_comm (p 6) (p 1), D_comm (p 6) (p 2), D_comm (p 6) (p 3),
      H.d00,H.d44,H.d04,H.d06,H.d46,H.d01,H.d02,H.d03,H.d14,H.d24,H.d34,H.d16,H.d26,H.d36,
      across, orient]
    ring

theorem sum0 (H : Cycle p a b c d e f g h u v w z) : 2 ≤ a+b :=
  H.section0.sum H.upper H.lg H.shift.shift.shift.shift.shift.shift.section0.range.1
    H.ld H.shift.shift.shift.section0.range.1

theorem link0 (H : Cycle p a b c d e f g h u v w z) : Link a b u := by
  apply H.section0.resolve H.upper H.lg H.shift.shift.shift.shift.shift.shift.section0.range.1
    H.ld H.shift.shift.shift.section0.range.1
  · intro small
    exact H.shift.shift.section0.lower (by linarith only [H.shift.sum0,small])
  · intro small
    exact H.shift.shift.shift.shift.shift.shift.section0.flip.lower
      (by linarith only [H.shift.shift.shift.shift.shift.shift.shift.sum0,small])

theorem periodic (H : Cycle p a b c d e f g h u v w z) :
    a = e ∧ b = f ∧ c = g ∧ d = h :=
  half_turn H.link0 H.shift.link0 H.shift.shift.link0 H.shift.shift.shift.link0
    H.shift.shift.shift.shift.link0 H.shift.shift.shift.shift.shift.link0
    H.shift.shift.shift.shift.shift.shift.link0 H.shift.shift.shift.shift.shift.shift.shift.link0

end Cycle
end
end Eight
