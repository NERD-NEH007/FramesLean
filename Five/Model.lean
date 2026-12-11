import Mathlib.Data.List.Sublists
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset

namespace FiveCensus
open Finset
abbrev I := Fin 5
abbrev Coeff := I → ℤ
/-- Signed counts of determinant terms with each Fourier exponent. -/
def terms : (d : ℕ) → (Fin d → I) → (Fin d → I) → Coeff
  | 0,_,_ => fun t => if t=0 then 1 else 0
  | d+1,r,c => fun t => ∑ j : Fin (d+1), (-1:ℤ)^j.val *
      terms d (r ∘ Fin.succ) (c ∘ j.succAbove) (t-r 0*c j)

/-- Four times the real part of a fifth root, in coordinates 1 and √5. -/
def real4 (x : I) : ℤ × ℤ := ![(4,0),(-1,1),(-1,-1),(-1,-1),(-1,1)] x
def score (a : Coeff) : ℤ × ℤ :=
  (∑ i, ∑ j, a i*a j*(real4 (i-j)).1,∑ i, ∑ j, a i*a j*(real4 (i-j)).2)

def values : ℕ → List (ℤ × ℤ)
  | 0 | 1 => [(4,0)]
  | 2 => [(10,-2),(10,2)]
  | 3 => [(50,-10),(50,10)]
  | 4 => [(500,0)]
  | 5 => [(12500,0)]
  | _ => []
end FiveCensus
