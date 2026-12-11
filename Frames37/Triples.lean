module
public import Frames37.Statement

/-!
The cyclic triples partition into the two seven-line Fano systems.
-/

@[expose] public section

namespace Frames37

def res (a : Fin 7) : Bool := a == 1 || a == 2 || a == 4
def cycle (t : Triple) : Bool :=
  let x := res (t.2.1 - t.1)
  let y := res (t.2.2 - t.2.1)
  let z := res (t.1 - t.2.2)
  (x == y) && (y == z)

def points (t : Triple) : Finset (Fin 7) := {t.1, t.2.1, t.2.2}

/-- The translates of {0,b,3} in increasing triple coordinates, for b = 1 or 2. -/
def lines (b : Fin 7) : Finset Triple :=
  triples.filter (fun t => ∃ a : Fin 7, points t = {a, a+b, a+3})

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem class_counts :
    (triples.filter (fun t => cycle t = false)).card = 21 ∧
    (triples.filter (fun t => cycle t = true)).card = 14 := by decide +kernel

theorem cycle_lines :
    triples.filter (fun t => cycle t = true) = lines 1 ∪ lines 2 ∧
    Disjoint (lines 1) (lines 2) ∧ (lines 1).card = 7 ∧ (lines 2).card = 7 := by
  decide +kernel

theorem fano_incidence : ∀ b ∈ ([1, 2] : List (Fin 7)), ∀ i j : Fin 7, i < j →
    ((lines b).filter (fun t => i ∈ points t ∧ j ∈ points t)).card = 1 := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> decide +kernel

end Frames37
