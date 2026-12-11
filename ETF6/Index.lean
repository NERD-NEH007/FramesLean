import ETF6.Relations
import Mathlib.Tactic.FinCases

namespace ETF6
def edgeForm : Fin 6 → Fin 6 → V := ![![(0:V),(0:V),(0:V),(0:V),(0:V),(0:V)],![(0:V),(0:V),(basis 1),(basis 2),(basis 3),(basis 4)],![(0:V),(-(basis 1)),(0:V),(basis 5),(basis 6),(basis 7)],![(0:V),(-(basis 2)),(-(basis 5)),(0:V),(basis 8),(basis 9)],![(0:V),(-(basis 3)),(-(basis 6)),(-(basis 8)),(0:V),(basis 10)],![(0:V),(-(basis 4)),(-(basis 7)),(-(basis 9)),(-(basis 10)),(0:V)]]
def rowPair : Fin 15 → Fin 6 × Fin 6 := ![(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
def other : Fin 15 → Fin 4 → Fin 6 := ![![2,3,4,5],![1,3,4,5],![1,2,4,5],![1,2,3,5],![1,2,3,4],![0,3,4,5],![0,2,4,5],![0,2,3,5],![0,2,3,4],![0,1,4,5],![0,1,3,5],![0,1,3,4],![0,1,2,5],![0,1,2,4],![0,1,2,3]]
def triangle : Fin 20 → Fin 6 × Fin 6 × Fin 6 := ![(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),(1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)]
def term (r : Fin 15) (n : Fin 4) : V :=
  edgeForm (rowPair r).1 (other r n) + edgeForm (other r n) (rowPair r).2
def positions : Fin 3 → Fin 2 → Fin 4 × Fin 4 :=
  ![![(0,1),(2,3)], ![(0,2),(1,3)], ![(0,3),(1,2)]]

set_option maxRecDepth 32000
set_option maxHeartbeats 0
theorem forms_correct : ∀ r k j,
    pairings r k j = basis 0 + term r (positions k j).1 - term r (positions k j).2 := by decide +kernel
theorem targets_correct : ∀ t, triangleTargets t = basis 0 + edgeForm (triangle t).1 (triangle t).2.1 +
    edgeForm (triangle t).2.1 (triangle t).2.2 + edgeForm (triangle t).2.2 (triangle t).1 := by decide +kernel
theorem distinct_vertices : ∀ t, (triangle t).1 < (triangle t).2.1 ∧ (triangle t).2.1 < (triangle t).2.2 :=
  by decide +kernel
theorem ordered_pair : ∀ r, (rowPair r).1 ≠ (rowPair r).2 := by decide +kernel
theorem other_indices : ∀ r n, (rowPair r).1 ≠ other r n ∧ other r n ≠ (rowPair r).2 := by decide +kernel
theorem reindex_six : ∀ r, Function.Bijective (![ (rowPair r).1, (rowPair r).2,other r 0,other r 1,other r 2,other r 3] : Fin 6 → Fin 6) := by decide +kernel
end ETF6
