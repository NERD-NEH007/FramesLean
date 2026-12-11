import Paley.Census
import Mathlib.Tactic.Linarith

namespace Paley
open Matrix
noncomputable section
open Classical in
def counts (F : Matrix (Fin 4) (Fin 8) ℂ) (c : ℝ) : ℕ :=
  (quads.filter (fun t => Complex.normSq (F.submatrix id (cols t)).det = c)).card

theorem distribution (F : Matrix (Fin 4) (Fin 8) ℂ) (hg : Fᴴ*F=gram) :
    counts F (1/98)=42 ∧ counts F (1/49)=28 ∧ quads.card=70 := by
  classical
  have key (k : ℤ) (v : ℝ) (hv : v=(7+(k:ℝ))/784) :
      counts F v = (quads.filter (fun t => (pf t)^2=k)).card := by
    unfold counts
    congr 1
    apply Finset.filter_congr
    intro t ht
    rw [minor_formula F hg t ht,hv]
    constructor
    · intro h
      exact_mod_cast (show (pf t:ℝ)^2=(k:ℝ) by linarith)
    · intro h
      rw [show (pf t:ℝ)^2=(k:ℝ) by exact_mod_cast h]
  rw [key 1 _ (by norm_num),key 9 _ (by norm_num)]
  exact census
end
end Paley
