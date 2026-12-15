import Eight.Contact

/-! A numerical bound on the full ordered sum for an ordered contact cycle. -/
namespace Eight
noncomputable section
open Finset

theorem sum8 (f : Fin 8 → ℝ) :
    ∑ i, f i = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7 := by
  simp [Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 2400000 in
theorem Cycle.total_eq {p : Fin 8 → V} {a b c d e f g h u v w z : ℝ}
    (H : Cycle p a b c d e f g h u v w z) :
    ∑ i, ∑ j, D (p i) (p j) = 2*(24+(a+b+c+d+e+f+g+h)+(u+v+w+z)) := by
  simp only [sum8]
  simp only [
    D_comm (p 1) (p 0),
    D_comm (p 2) (p 0),
    D_comm (p 3) (p 0),
    D_comm (p 4) (p 0),
    D_comm (p 5) (p 0),
    D_comm (p 6) (p 0),
    D_comm (p 7) (p 0),
    D_comm (p 2) (p 1),
    D_comm (p 3) (p 1),
    D_comm (p 4) (p 1),
    D_comm (p 5) (p 1),
    D_comm (p 6) (p 1),
    D_comm (p 7) (p 1),
    D_comm (p 3) (p 2),
    D_comm (p 4) (p 2),
    D_comm (p 5) (p 2),
    D_comm (p 6) (p 2),
    D_comm (p 7) (p 2),
    D_comm (p 4) (p 3),
    D_comm (p 5) (p 3),
    D_comm (p 6) (p 3),
    D_comm (p 7) (p 3),
    D_comm (p 5) (p 4),
    D_comm (p 6) (p 4),
    D_comm (p 7) (p 4),
    D_comm (p 6) (p 5),
    D_comm (p 7) (p 5),
    D_comm (p 7) (p 6),
    H.d00,H.d01,H.d02,H.d03,H.d04,H.d05,H.d06,H.d07,H.d11,H.d12,H.d13,H.d14,H.d15,H.d16,H.d17,H.d22,H.d23,H.d24,H.d25,H.d26,H.d27,H.d33,H.d34,H.d35,H.d36,H.d37,H.d44,H.d45,H.d46,H.d47,H.d55,H.d56,H.d57,H.d66,H.d67,H.d77]
  ring

def Readings (p : Fin 8 → V) :=
  2*(32+8*Real.sqrt 2) ≤ (∑ i, ∑ j, D (p i) (p j)) ∧
  ((∑ i, ∑ j, D (p i) (p j)) ≤ 2*(32+8*Real.sqrt 2) →
   ∀ i, D (p i) (p (i+3)) = 1+Real.sqrt 2 ∧ D (p i) (p (i+4)) = 2)

theorem Cycle.readings {p : Fin 8 → V} {a b c d e f g h u v w z : ℝ}
    (H : Cycle p a b c d e f g h u v w z) : Readings p := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := H.periodic
  unfold Readings
  rw [H.total_eq]
  constructor
  · linarith only [H.sharp]
  intro hcost
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := H.table.rigid (by linarith only [hcost])
  intro i
  fin_cases i
  · exact ⟨H.d03, H.d04⟩
  · exact ⟨H.d14, H.d15⟩
  · exact ⟨H.d25, H.d26⟩
  · exact ⟨H.d36, H.d37⟩
  · exact ⟨H.d47, (D_comm (p 4) (p 0)).trans H.d04⟩
  · exact ⟨(D_comm (p 5) (p 0)).trans H.d05, (D_comm (p 5) (p 1)).trans H.d15⟩
  · exact ⟨(D_comm (p 6) (p 1)).trans H.d16, (D_comm (p 6) (p 2)).trans H.d26⟩
  · exact ⟨(D_comm (p 7) (p 2)).trans H.d27, (D_comm (p 7) (p 3)).trans H.d37⟩

theorem ordered_bound (p : Fin 8 → V)
    (hz : ∀ i, D (p i) (p i) = 0)
    (h : ∀ i j, i ≠ j → 1 ≤ D (p i) (p j))
    (ht : ∀ i, D (p i) (p (i+1)) = 1 ∧ D (p i) (p (i+2)) = 1) :
    Readings p := by
  let a := D (p 0) (p 3) - 1
  let b := D (p 1) (p 4) - 1
  let c := D (p 2) (p 5) - 1
  let d := D (p 3) (p 6) - 1
  let e := D (p 4) (p 7) - 1
  let f := D (p 0) (p 5) - 1
  let g := D (p 1) (p 6) - 1
  let h' := D (p 2) (p 7) - 1
  let u := D (p 0) (p 4)
  let v := D (p 1) (p 5)
  let w := D (p 2) (p 6)
  let z := D (p 3) (p 7)
  apply Cycle.readings (a := a) (b := b) (c := c) (d := d) (e := e) (f := f)
    (g := g) (h := h') (u := u) (v := v) (w := w) (z := z)
  constructor
  · exact sub_nonneg.mpr (h 0 3 (by decide))
  · exact sub_nonneg.mpr (h 1 4 (by decide))
  · exact sub_nonneg.mpr (h 2 5 (by decide))
  · exact sub_nonneg.mpr (h 3 6 (by decide))
  · exact sub_nonneg.mpr (h 4 7 (by decide))
  · exact sub_nonneg.mpr (h 0 5 (by decide))
  · exact sub_nonneg.mpr (h 1 6 (by decide))
  · exact sub_nonneg.mpr (h 2 7 (by decide))
  · exact (h 0 4 (by decide))
  · exact (h 1 5 (by decide))
  · exact (h 2 6 (by decide))
  · exact (h 3 7 (by decide))
  · exact hz 0
  · exact (ht 0).1
  · exact (ht 0).2
  · unfold a; ring
  · rfl
  · unfold f; ring
  · exact (D_comm (p 0) (p 6)).trans (ht 6).2
  · exact (D_comm (p 0) (p 7)).trans (ht 7).1
  · exact hz 1
  · exact (ht 1).1
  · exact (ht 1).2
  · unfold b; ring
  · rfl
  · unfold g; ring
  · exact (D_comm (p 1) (p 7)).trans (ht 7).2
  · exact hz 2
  · exact (ht 2).1
  · exact (ht 2).2
  · unfold c; ring
  · rfl
  · unfold h'; ring
  · exact hz 3
  · exact (ht 3).1
  · exact (ht 3).2
  · unfold d; ring
  · rfl
  · exact hz 4
  · exact (ht 4).1
  · exact (ht 4).2
  · unfold e; ring
  · exact hz 5
  · exact (ht 5).1
  · exact (ht 5).2
  · exact hz 6
  · exact (ht 6).1
  · exact hz 7

end
end Eight
