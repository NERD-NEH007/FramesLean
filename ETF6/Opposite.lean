import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ETF6
open Complex
/-- Four complex units of zero sum are two opposite pairs. -/
theorem opposite_pairs {a b c d : ℂ} (ha : normSq a=1) (hb : normSq b=1)
    (hc : normSq c=1) (hd : normSq d=1) (h : a+b+c+d=0) :
    (a+b=0 ∧ c+d=0) ∨ (a+c=0 ∧ b+d=0) ∨ (a+d=0 ∧ b+c=0) := by
  have unit (x : ℂ) (hx : normSq x=1) : x*star x=1 := by
    rw [Complex.star_def,Complex.mul_conj,hx,Complex.ofReal_one]
  have e1 := unit a ha
  have e2 := unit b hb
  have e3 := unit c hc
  have e4 := unit d hd
  have hh : star a+star b+star c+star d=0 := by simpa using congrArg (star : ℂ → ℂ) h
  have e : (a+b)*(a+c)*(a+d)=0 := by
    linear_combination a^2*h + a*b*c*d*hh - b*c*d*(e1) - a*c*d*e2 - a*b*d*e3 - a*b*c*e4
  rcases mul_eq_zero.mp e with hbc|had
  · rcases mul_eq_zero.mp hbc with hab|hac
    · exact Or.inl ⟨hab,by linear_combination h - hab⟩
    · exact Or.inr (Or.inl ⟨hac,by linear_combination h - hac⟩)
  · exact Or.inr (Or.inr ⟨had,by linear_combination h - had⟩)
end ETF6
