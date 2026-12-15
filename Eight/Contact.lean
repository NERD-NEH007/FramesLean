import Eight.Blocks
import Eight.Cycle
import Eight.Four

/-! The antiprism contact pattern forces the sharp raw cost. -/
namespace Eight.Cycle
noncomputable section
variable {p : Fin 8 → V} {a b c d u v w z : ℝ}

set_option maxHeartbeats 3600000 in
theorem table (H : Cycle p a b c d a b c d u v w z) : Table a b c d u v w z := by
  let P0 := p 0 + p 4
  let Q0 := p 0 - p 4
  let P1 := p 1 + p 5
  let Q1 := p 1 - p 5
  let P2 := p 2 + p 6
  let Q2 := p 2 - p 6
  let P3 := p 3 + p 7
  let Q3 := p 3 - p 7
  have PP00 : B P0 P0 = u := by
    unfold P0
    rw [B_sum, D_comm (p 4) (p 0), H.d00, H.d04, H.d44]
    ring
  have PP01 : B P0 P1 = 2+b := by
    unfold P0 P1
    rw [B_sum, D_comm (p 4) (p 1), H.d01, H.d05, H.d14, H.d45]
    ring
  have PP02 : B P0 P2 = 2 := by
    unfold P0 P2
    rw [B_sum, D_comm (p 4) (p 2), H.d02, H.d06, H.d24, H.d46]
    ring
  have PP03 : B P0 P3 = 2+a := by
    unfold P0 P3
    rw [B_sum, D_comm (p 4) (p 3), H.d03, H.d07, H.d34, H.d47]
    ring
  have PP11 : B P1 P1 = v := by
    unfold P1
    rw [B_sum, D_comm (p 5) (p 1), H.d11, H.d15, H.d55]
    ring
  have PP12 : B P1 P2 = 2+c := by
    unfold P1 P2
    rw [B_sum, D_comm (p 5) (p 2), H.d12, H.d16, H.d25, H.d56]
    ring
  have PP13 : B P1 P3 = 2 := by
    unfold P1 P3
    rw [B_sum, D_comm (p 5) (p 3), H.d13, H.d17, H.d35, H.d57]
    ring
  have PP22 : B P2 P2 = w := by
    unfold P2
    rw [B_sum, D_comm (p 6) (p 2), H.d22, H.d26, H.d66]
    ring
  have PP23 : B P2 P3 = 2+d := by
    unfold P2 P3
    rw [B_sum, D_comm (p 6) (p 3), H.d23, H.d27, H.d36, H.d67]
    ring
  have PP33 : B P3 P3 = z := by
    unfold P3
    rw [B_sum, D_comm (p 7) (p 3), H.d33, H.d37, H.d77]
    ring
  have QQ00 : B Q0 Q0 = -u := by
    unfold Q0
    rw [B_diff, D_comm (p 4) (p 0), H.d00, H.d04, H.d44]
    ring
  have QQ01 : B Q0 Q1 = -b := by
    unfold Q0 Q1
    rw [B_diff, D_comm (p 4) (p 1), H.d01, H.d05, H.d14, H.d45]
    ring
  have QQ02 : B Q0 Q2 = 0 := by
    unfold Q0 Q2
    rw [B_diff, D_comm (p 4) (p 2), H.d02, H.d06, H.d24, H.d46]
    ring
  have QQ03 : B Q0 Q3 = a := by
    unfold Q0 Q3
    rw [B_diff, D_comm (p 4) (p 3), H.d03, H.d07, H.d34, H.d47]
    ring
  have QQ11 : B Q1 Q1 = -v := by
    unfold Q1
    rw [B_diff, D_comm (p 5) (p 1), H.d11, H.d15, H.d55]
    ring
  have QQ12 : B Q1 Q2 = -c := by
    unfold Q1 Q2
    rw [B_diff, D_comm (p 5) (p 2), H.d12, H.d16, H.d25, H.d56]
    ring
  have QQ13 : B Q1 Q3 = 0 := by
    unfold Q1 Q3
    rw [B_diff, D_comm (p 5) (p 3), H.d13, H.d17, H.d35, H.d57]
    ring
  have QQ22 : B Q2 Q2 = -w := by
    unfold Q2
    rw [B_diff, D_comm (p 6) (p 2), H.d22, H.d26, H.d66]
    ring
  have QQ23 : B Q2 Q3 = -d := by
    unfold Q2 Q3
    rw [B_diff, D_comm (p 6) (p 3), H.d23, H.d27, H.d36, H.d67]
    ring
  have QQ33 : B Q3 Q3 = -z := by
    unfold Q3
    rw [B_diff, D_comm (p 7) (p 3), H.d33, H.d37, H.d77]
    ring
  have PQ00 : B P0 Q0 = 0 := by
    unfold P0 Q0
    rw [B_both, D_comm (p 4) (p 0), H.d00, H.d04, H.d44]
    ring
  have PQ01 : B P0 Q1 = 0 := by
    unfold P0 Q1
    rw [B_both, D_comm (p 4) (p 1), H.d01, H.d05, H.d14, H.d45]
    ring
  have PQ02 : B P0 Q2 = 0 := by
    unfold P0 Q2
    rw [B_both, D_comm (p 4) (p 2), H.d02, H.d06, H.d24, H.d46]
    ring
  have PQ03 : B P0 Q3 = 0 := by
    unfold P0 Q3
    rw [B_both, D_comm (p 4) (p 3), H.d03, H.d07, H.d34, H.d47]
    ring
  have PQ10 : B P1 Q0 = 0 := by
    unfold P1 Q0
    rw [B_both, D_comm (p 1) (p 0), D_comm (p 5) (p 0), D_comm (p 5) (p 4), H.d01, H.d14, H.d05, H.d45]
    ring
  have PQ11 : B P1 Q1 = 0 := by
    unfold P1 Q1
    rw [B_both, D_comm (p 5) (p 1), H.d11, H.d15, H.d55]
    ring
  have PQ12 : B P1 Q2 = 0 := by
    unfold P1 Q2
    rw [B_both, D_comm (p 5) (p 2), H.d12, H.d16, H.d25, H.d56]
    ring
  have PQ13 : B P1 Q3 = 0 := by
    unfold P1 Q3
    rw [B_both, D_comm (p 5) (p 3), H.d13, H.d17, H.d35, H.d57]
    ring
  have PQ20 : B P2 Q0 = 0 := by
    unfold P2 Q0
    rw [B_both, D_comm (p 2) (p 0), D_comm (p 6) (p 0), D_comm (p 6) (p 4), H.d02, H.d24, H.d06, H.d46]
    ring
  have PQ22 : B P2 Q2 = 0 := by
    unfold P2 Q2
    rw [B_both, D_comm (p 6) (p 2), H.d22, H.d26, H.d66]
    ring
  have PQ30 : B P3 Q0 = 0 := by
    unfold P3 Q0
    rw [B_both, D_comm (p 3) (p 0), D_comm (p 7) (p 0), D_comm (p 7) (p 4), H.d03, H.d34, H.d07, H.d47]
    ring
  have PQ32 : B P3 Q2 = 0 := by
    unfold P3 Q2
    rw [B_both, D_comm (p 3) (p 2), D_comm (p 7) (p 2), D_comm (p 7) (p 6), H.d23, H.d36, H.d27, H.d67]
    ring
  have hu : 0 < u := by linarith [H.lu]
  have hv : 0 < v := by linarith [H.lv]
  have hw : 0 < w := by linarith [H.lw]
  have hz : 0 < z := by linarith [H.lz]
  refine ⟨H.link0, H.shift.link0, H.shift.shift.link0, H.shift.shift.shift.link0,
    ?_, ?_, H.opposite, H.shift.opposite⟩
  · have r1 := project hu hw PP00 QQ00 QQ22 QQ11 PQ00 PQ02 PQ01 QQ02 QQ01
      ((B_comm Q2 Q1).trans QQ12)
    have r3 := project hu hw PP00 QQ00 QQ22 QQ33 PQ00 PQ02 PQ03 QQ02 QQ03 QQ23
    have r0 := project hv hz PP11 QQ11 QQ33 QQ00 PQ11 PQ13 PQ10 QQ13
      ((B_comm Q1 Q0).trans QQ01) ((B_comm Q3 Q0).trans QQ03)
    have r2 := project hv hz PP11 QQ11 QQ33 QQ22 PQ11 PQ13 PQ12 QQ13 QQ12
      ((B_comm Q3 Q2).trans QQ23)
    simp only [neg_sq] at r0 r1 r2 r3
    simp only [liftCost, add_div]
    linarith only [r0,r1,r2,r3]
  · have e := cross_id hu hw QQ00 QQ22 QQ02 PQ00 PQ02 PQ20 PQ22 PQ10 PQ12 PQ30 PQ32
    rw [PP01,PP23,PP03,B_comm P2 P1,PP12,PP00,PP22,PP02,PP11,PP33,PP13] at e
    linarith only [e]

theorem sharp {e f g h : ℝ} (H : Cycle p a b c d e f g h u v w z) :
    32 + 8*Real.sqrt 2 ≤ 24 + (a+b+c+d+e+f+g+h) + (u+v+w+z) := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := H.periodic
  linarith only [H.table.sharp]

end
end Eight.Cycle
