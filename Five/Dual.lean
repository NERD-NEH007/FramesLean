import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith

namespace Five
abbrev V := Fin 5 → ℤ
/-- Moment constraints after averaging over row permutations. -/
theorem moment_dual (g : V → ℝ)
    (perm : ∀ (v : V) (σ : Equiv.Perm (Fin 5)), g (v ∘ σ)=g v)
    (neg : ∀ v, g (-v)=g v)
    (rec : ∀ a b c d e : ℤ,
      g ![a+1,b,c,d,e]+g ![a,b+1,c,d,e]+g ![a,b,c+1,d,e]+
      g ![a,b,c,d+1,e]+g ![a,b,c,d,e+1]=25)
    (at_zero : g ![0,0,0,0,0]=25) (lo : ∀ v, 0≤g v) (hi : ∀ v, g v≤25) :
    g ![-5,0,0,0,5]=25 := by
  have canon (v w : V) (f : Fin 5 → Fin 5) (hf : Function.Bijective f)
      (h : v=w ∘ f ∨ v=(-w) ∘ f) : g v=g w := by
    let σ := Equiv.ofBijective f hf
    rcases h with h | h
    · exact (congrArg g h).trans (perm _ σ)
    · exact (congrArg g h).trans ((perm _ σ).trans (neg _))
  have e0 : g ![-4,0,0,0,4]+g ![-5,0,0,1,4]+g ![-5,0,0,1,4]+g ![-5,0,0,1,4]+g ![-5,0,0,0,5]=25 := by
    have h := rec (-5) 0 0 0 4
    change g ![-4,0,0,0,4]+g ![-5,1,0,0,4]+g ![-5,0,1,0,4]+g ![-5,0,0,1,4]+g ![-5,0,0,0,5]=25 at h
    rw [canon ![-5,1,0,0,4] ![-5,0,0,1,4] ![0,3,1,2,4] (by decide +kernel) (by decide +kernel),
      canon ![-5,0,1,0,4] ![-5,0,0,1,4] ![0,1,3,2,4] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e1 : g ![-4,0,0,1,3]+g ![-5,0,1,1,3]+g ![-5,0,1,1,3]+g ![-5,0,0,2,3]+g ![-5,0,0,1,4]=25 := by
    have h := rec (-5) 0 0 1 3
    change g ![-4,0,0,1,3]+g ![-5,1,0,1,3]+g ![-5,0,1,1,3]+g ![-5,0,0,2,3]+g ![-5,0,0,1,4]=25 at h
    rw [canon ![-5,1,0,1,3] ![-5,0,1,1,3] ![0,2,1,3,4] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e2 : g ![-4,0,0,2,2]+g ![-5,0,1,2,2]+g ![-5,0,1,2,2]+g ![-5,0,0,2,3]+g ![-5,0,0,2,3]=25 := by
    have h := rec (-5) 0 0 2 2
    change g ![-4,0,0,2,2]+g ![-5,1,0,2,2]+g ![-5,0,1,2,2]+g ![-5,0,0,3,2]+g ![-5,0,0,2,3]=25 at h
    rw [canon ![-5,1,0,2,2] ![-5,0,1,2,2] ![0,2,1,3,4] (by decide +kernel) (by decide +kernel),
      canon ![-5,0,0,3,2] ![-5,0,0,2,3] ![0,1,2,4,3] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e3 : g ![-4,0,1,1,2]+g ![-5,1,1,1,2]+g ![-5,0,1,2,2]+g ![-5,0,1,2,2]+g ![-5,0,1,1,3]=25 := by
    have h := rec (-5) 0 1 1 2
    change g ![-4,0,1,1,2]+g ![-5,1,1,1,2]+g ![-5,0,2,1,2]+g ![-5,0,1,2,2]+g ![-5,0,1,1,3]=25 at h
    rw [canon ![-5,0,2,1,2] ![-5,0,1,2,2] ![0,1,3,2,4] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e4 : g ![-4,1,1,1,1]+g ![-5,1,1,1,2]+g ![-5,1,1,1,2]+g ![-5,1,1,1,2]+g ![-5,1,1,1,2]=25 := by
    have h := rec (-5) 1 1 1 1
    change g ![-4,1,1,1,1]+g ![-5,2,1,1,1]+g ![-5,1,2,1,1]+g ![-5,1,1,2,1]+g ![-5,1,1,1,2]=25 at h
    rw [canon ![-5,2,1,1,1] ![-5,1,1,1,2] ![0,4,1,2,3] (by decide +kernel) (by decide +kernel),
      canon ![-5,1,2,1,1] ![-5,1,1,1,2] ![0,1,4,2,3] (by decide +kernel) (by decide +kernel),
      canon ![-5,1,1,2,1] ![-5,1,1,1,2] ![0,1,2,4,3] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e9 : g ![-3,0,0,0,3]+g ![-4,0,0,1,3]+g ![-4,0,0,1,3]+g ![-4,0,0,1,3]+g ![-4,0,0,0,4]=25 := by
    have h := rec (-4) 0 0 0 3
    change g ![-3,0,0,0,3]+g ![-4,1,0,0,3]+g ![-4,0,1,0,3]+g ![-4,0,0,1,3]+g ![-4,0,0,0,4]=25 at h
    rw [canon ![-4,1,0,0,3] ![-4,0,0,1,3] ![0,3,1,2,4] (by decide +kernel) (by decide +kernel),
      canon ![-4,0,1,0,3] ![-4,0,0,1,3] ![0,1,3,2,4] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e10 : g ![-3,0,0,1,2]+g ![-4,0,1,1,2]+g ![-4,0,1,1,2]+g ![-4,0,0,2,2]+g ![-4,0,0,1,3]=25 := by
    have h := rec (-4) 0 0 1 2
    change g ![-3,0,0,1,2]+g ![-4,1,0,1,2]+g ![-4,0,1,1,2]+g ![-4,0,0,2,2]+g ![-4,0,0,1,3]=25 at h
    rw [canon ![-4,1,0,1,2] ![-4,0,1,1,2] ![0,2,1,3,4] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e12 : g ![-4,0,0,2,2]+g ![-4,0,0,1,3]+g ![-4,-1,0,2,3]+g ![-4,-1,0,2,3]+g ![-5,0,0,2,3]=25 := by
    have h := rec (-3) (-2) 0 0 4
    change g ![-2,-2,0,0,4]+g ![-3,-1,0,0,4]+g ![-3,-2,1,0,4]+g ![-3,-2,0,1,4]+g ![-3,-2,0,0,5]=25 at h
    rw [canon ![-2,-2,0,0,4] ![-4,0,0,2,2] ![3,4,1,2,0] (by decide +kernel) (by decide +kernel),
      canon ![-3,-1,0,0,4] ![-4,0,0,1,3] ![4,3,1,2,0] (by decide +kernel) (by decide +kernel),
      canon ![-3,-2,1,0,4] ![-4,-1,0,2,3] ![4,3,1,2,0] (by decide +kernel) (by decide +kernel),
      canon ![-3,-2,0,1,4] ![-4,-1,0,2,3] ![4,3,2,1,0] (by decide +kernel) (by decide +kernel),
      canon ![-3,-2,0,0,5] ![-5,0,0,2,3] ![4,3,1,2,0] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e13 : g ![-3,-1,0,2,2]+g ![-3,-1,0,1,3]+g ![-3,-2,1,1,3]+g ![-3,-2,0,2,3]+g ![-4,-1,0,2,3]=25 := by
    have h := rec (-3) (-2) 0 1 3
    change g ![-2,-2,0,1,3]+g ![-3,-1,0,1,3]+g ![-3,-2,1,1,3]+g ![-3,-2,0,2,3]+g ![-3,-2,0,1,4]=25 at h
    rw [canon ![-2,-2,0,1,3] ![-3,-1,0,2,2] ![3,4,2,1,0] (by decide +kernel) (by decide +kernel),
      canon ![-3,-2,0,1,4] ![-4,-1,0,2,3] ![4,3,2,1,0] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e14 : g ![-2,-2,0,2,2]+g ![-3,-1,0,2,2]+g ![-3,-2,1,2,2]+g ![-3,-2,0,2,3]+g ![-3,-2,0,2,3]=25 := by
    have h := rec (-3) (-2) 0 2 2
    change g ![-2,-2,0,2,2]+g ![-3,-1,0,2,2]+g ![-3,-2,1,2,2]+g ![-3,-2,0,3,2]+g ![-3,-2,0,2,3]=25 at h
    rw [canon ![-3,-2,0,3,2] ![-3,-2,0,2,3] ![0,1,2,4,3] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e15 : g ![-2,-2,1,1,2]+g ![-3,-1,1,1,2]+g ![-3,-2,1,2,2]+g ![-3,-2,1,2,2]+g ![-3,-2,1,1,3]=25 := by
    have h := rec (-3) (-2) 1 1 2
    change g ![-2,-2,1,1,2]+g ![-3,-1,1,1,2]+g ![-3,-2,2,1,2]+g ![-3,-2,1,2,2]+g ![-3,-2,1,1,3]=25 at h
    rw [canon ![-3,-2,2,1,2] ![-3,-2,1,2,2] ![0,1,3,2,4] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e18 : g ![-2,-2,1,1,2]+g ![-3,-1,0,2,2]+g ![-3,-1,0,2,2]+g ![-3,-2,1,1,3]+g ![-3,-2,1,1,3]=25 := by
    have h := rec (-3) (-1) (-1) 2 2
    change g ![-2,-1,-1,2,2]+g ![-3,0,-1,2,2]+g ![-3,-1,0,2,2]+g ![-3,-1,-1,3,2]+g ![-3,-1,-1,2,3]=25 at h
    rw [canon ![-2,-1,-1,2,2] ![-2,-2,1,1,2] ![4,2,3,0,1] (by decide +kernel) (by decide +kernel),
      canon ![-3,0,-1,2,2] ![-3,-1,0,2,2] ![0,2,1,3,4] (by decide +kernel) (by decide +kernel),
      canon ![-3,-1,-1,3,2] ![-3,-2,1,1,3] ![4,2,3,0,1] (by decide +kernel) (by decide +kernel),
      canon ![-3,-1,-1,2,3] ![-3,-2,1,1,3] ![4,2,3,1,0] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e20 : g ![-2,-1,0,1,2]+g ![-3,0,0,1,2]+g ![-3,-1,1,1,2]+g ![-3,-1,0,2,2]+g ![-3,-1,0,1,3]=25 := by
    have h := rec (-3) (-1) 0 1 2
    change g ![-2,-1,0,1,2]+g ![-3,0,0,1,2]+g ![-3,-1,1,1,2]+g ![-3,-1,0,2,2]+g ![-3,-1,0,1,3]=25 at h
    exact h
  have e21 : g ![-2,-1,1,1,1]+g ![-3,0,1,1,1]+g ![-3,-1,1,1,2]+g ![-3,-1,1,1,2]+g ![-3,-1,1,1,2]=25 := by
    have h := rec (-3) (-1) 1 1 1
    change g ![-2,-1,1,1,1]+g ![-3,0,1,1,1]+g ![-3,-1,2,1,1]+g ![-3,-1,1,2,1]+g ![-3,-1,1,1,2]=25 at h
    rw [canon ![-3,-1,2,1,1] ![-3,-1,1,1,2] ![0,1,4,2,3] (by decide +kernel) (by decide +kernel),
      canon ![-3,-1,1,2,1] ![-3,-1,1,1,2] ![0,1,2,4,3] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e22 : g ![-2,0,0,0,2]+g ![-3,0,0,1,2]+g ![-3,0,0,1,2]+g ![-3,0,0,1,2]+g ![-3,0,0,0,3]=25 := by
    have h := rec (-3) 0 0 0 2
    change g ![-2,0,0,0,2]+g ![-3,1,0,0,2]+g ![-3,0,1,0,2]+g ![-3,0,0,1,2]+g ![-3,0,0,0,3]=25 at h
    rw [canon ![-3,1,0,0,2] ![-3,0,0,1,2] ![0,3,1,2,4] (by decide +kernel) (by decide +kernel),
      canon ![-3,0,1,0,2] ![-3,0,0,1,2] ![0,1,3,2,4] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e23 : g ![-2,0,0,1,1]+g ![-3,0,1,1,1]+g ![-3,0,1,1,1]+g ![-3,0,0,1,2]+g ![-3,0,0,1,2]=25 := by
    have h := rec (-3) 0 0 1 1
    change g ![-2,0,0,1,1]+g ![-3,1,0,1,1]+g ![-3,0,1,1,1]+g ![-3,0,0,2,1]+g ![-3,0,0,1,2]=25 at h
    rw [canon ![-3,1,0,1,1] ![-3,0,1,1,1] ![0,2,1,3,4] (by decide +kernel) (by decide +kernel),
      canon ![-3,0,0,2,1] ![-3,0,0,1,2] ![0,1,2,4,3] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e26 : g ![-2,-2,1,1,2]+g ![-2,-2,1,1,2]+g ![-2,-2,0,2,2]+g ![-3,-2,1,2,2]+g ![-3,-2,1,2,2]=25 := by
    have h := rec (-2) (-2) (-1) 2 2
    change g ![-1,-2,-1,2,2]+g ![-2,-1,-1,2,2]+g ![-2,-2,0,2,2]+g ![-2,-2,-1,3,2]+g ![-2,-2,-1,2,3]=25 at h
    rw [canon ![-1,-2,-1,2,2] ![-2,-2,1,1,2] ![2,4,3,0,1] (by decide +kernel) (by decide +kernel),
      canon ![-2,-1,-1,2,2] ![-2,-2,1,1,2] ![4,2,3,0,1] (by decide +kernel) (by decide +kernel),
      canon ![-2,-2,-1,3,2] ![-3,-2,1,2,2] ![3,4,2,0,1] (by decide +kernel) (by decide +kernel),
      canon ![-2,-2,-1,2,3] ![-3,-2,1,2,2] ![3,4,2,1,0] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e27 : g ![-3,0,0,1,2]+g ![-3,0,0,1,2]+g ![-3,-1,0,2,2]+g ![-3,-1,0,2,2]+g ![-4,0,0,2,2]=25 := by
    have h := rec (-2) (-2) 0 0 3
    change g ![-1,-2,0,0,3]+g ![-2,-1,0,0,3]+g ![-2,-2,1,0,3]+g ![-2,-2,0,1,3]+g ![-2,-2,0,0,4]=25 at h
    rw [canon ![-1,-2,0,0,3] ![-3,0,0,1,2] ![3,4,1,2,0] (by decide +kernel) (by decide +kernel),
      canon ![-2,-1,0,0,3] ![-3,0,0,1,2] ![4,3,1,2,0] (by decide +kernel) (by decide +kernel),
      canon ![-2,-2,1,0,3] ![-3,-1,0,2,2] ![3,4,1,2,0] (by decide +kernel) (by decide +kernel),
      canon ![-2,-2,0,1,3] ![-3,-1,0,2,2] ![3,4,2,1,0] (by decide +kernel) (by decide +kernel),
      canon ![-2,-2,0,0,4] ![-4,0,0,2,2] ![3,4,1,2,0] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e29 : g ![-2,-1,1,1,1]+g ![-2,-1,1,1,1]+g ![-2,-2,1,1,2]+g ![-2,-2,1,1,2]+g ![-2,-2,1,1,2]=25 := by
    have h := rec (-2) (-2) 1 1 1
    change g ![-1,-2,1,1,1]+g ![-2,-1,1,1,1]+g ![-2,-2,2,1,1]+g ![-2,-2,1,2,1]+g ![-2,-2,1,1,2]=25 at h
    rw [canon ![-1,-2,1,1,1] ![-2,-1,1,1,1] ![1,0,2,3,4] (by decide +kernel) (by decide +kernel),
      canon ![-2,-2,2,1,1] ![-2,-2,1,1,2] ![0,1,4,2,3] (by decide +kernel) (by decide +kernel),
      canon ![-2,-2,1,2,1] ![-2,-2,1,1,2] ![0,1,2,4,3] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e30 : g ![-4,1,1,1,1]+g ![-4,0,1,1,2]+g ![-4,0,1,1,2]+g ![-4,0,1,1,2]+g ![-5,1,1,1,2]=25 := by
    have h := rec (-2) (-1) (-1) (-1) 4
    change g ![-1,-1,-1,-1,4]+g ![-2,0,-1,-1,4]+g ![-2,-1,0,-1,4]+g ![-2,-1,-1,0,4]+g ![-2,-1,-1,-1,5]=25 at h
    rw [canon ![-1,-1,-1,-1,4] ![-4,1,1,1,1] ![1,2,3,4,0] (by decide +kernel) (by decide +kernel),
      canon ![-2,0,-1,-1,4] ![-4,0,1,1,2] ![4,1,2,3,0] (by decide +kernel) (by decide +kernel),
      canon ![-2,-1,0,-1,4] ![-4,0,1,1,2] ![4,2,1,3,0] (by decide +kernel) (by decide +kernel),
      canon ![-2,-1,-1,0,4] ![-4,0,1,1,2] ![4,2,3,1,0] (by decide +kernel) (by decide +kernel),
      canon ![-2,-1,-1,-1,5] ![-5,1,1,1,2] ![4,1,2,3,0] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e32 : g ![-2,-1,1,1,1]+g ![-2,-1,0,1,2]+g ![-2,-1,0,1,2]+g ![-2,-2,1,1,2]+g ![-3,-1,1,1,2]=25 := by
    have h := rec (-2) (-1) (-1) 1 2
    change g ![-1,-1,-1,1,2]+g ![-2,0,-1,1,2]+g ![-2,-1,0,1,2]+g ![-2,-1,-1,2,2]+g ![-2,-1,-1,1,3]=25 at h
    rw [canon ![-1,-1,-1,1,2] ![-2,-1,1,1,1] ![2,3,4,1,0] (by decide +kernel) (by decide +kernel),
      canon ![-2,0,-1,1,2] ![-2,-1,0,1,2] ![0,2,1,3,4] (by decide +kernel) (by decide +kernel),
      canon ![-2,-1,-1,2,2] ![-2,-2,1,1,2] ![4,2,3,0,1] (by decide +kernel) (by decide +kernel),
      canon ![-2,-1,-1,1,3] ![-3,-1,1,1,2] ![4,2,3,1,0] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e35 : g ![-1,0,0,0,1]+g ![-2,0,0,1,1]+g ![-2,0,0,1,1]+g ![-2,0,0,1,1]+g ![-2,0,0,0,2]=25 := by
    have h := rec (-2) 0 0 0 1
    change g ![-1,0,0,0,1]+g ![-2,1,0,0,1]+g ![-2,0,1,0,1]+g ![-2,0,0,1,1]+g ![-2,0,0,0,2]=25 at h
    rw [canon ![-2,1,0,0,1] ![-2,0,0,1,1] ![0,3,1,2,4] (by decide +kernel) (by decide +kernel),
      canon ![-2,0,1,0,1] ![-2,0,0,1,1] ![0,1,3,2,4] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e36 : g ![-3,0,1,1,1]+g ![-3,0,1,1,1]+g ![-3,0,1,1,1]+g ![-3,0,1,1,1]+g ![-4,1,1,1,1]=25 := by
    have h := rec (-1) (-1) (-1) (-1) 3
    change g ![0,-1,-1,-1,3]+g ![-1,0,-1,-1,3]+g ![-1,-1,0,-1,3]+g ![-1,-1,-1,0,3]+g ![-1,-1,-1,-1,4]=25 at h
    rw [canon ![0,-1,-1,-1,3] ![-3,0,1,1,1] ![1,2,3,4,0] (by decide +kernel) (by decide +kernel),
      canon ![-1,0,-1,-1,3] ![-3,0,1,1,1] ![2,1,3,4,0] (by decide +kernel) (by decide +kernel),
      canon ![-1,-1,0,-1,3] ![-3,0,1,1,1] ![2,3,1,4,0] (by decide +kernel) (by decide +kernel),
      canon ![-1,-1,-1,0,3] ![-3,0,1,1,1] ![2,3,4,1,0] (by decide +kernel) (by decide +kernel),
      canon ![-1,-1,-1,-1,4] ![-4,1,1,1,1] ![1,2,3,4,0] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e38 : g ![-1,-1,0,1,1]+g ![-1,-1,0,1,1]+g ![-1,-1,0,1,1]+g ![-2,-1,1,1,1]+g ![-2,-1,1,1,1]=25 := by
    have h := rec (-1) (-1) (-1) 1 1
    change g ![0,-1,-1,1,1]+g ![-1,0,-1,1,1]+g ![-1,-1,0,1,1]+g ![-1,-1,-1,2,1]+g ![-1,-1,-1,1,2]=25 at h
    rw [canon ![0,-1,-1,1,1] ![-1,-1,0,1,1] ![2,0,1,3,4] (by decide +kernel) (by decide +kernel),
      canon ![-1,0,-1,1,1] ![-1,-1,0,1,1] ![0,2,1,3,4] (by decide +kernel) (by decide +kernel),
      canon ![-1,-1,-1,2,1] ![-2,-1,1,1,1] ![2,3,4,0,1] (by decide +kernel) (by decide +kernel),
      canon ![-1,-1,-1,1,2] ![-2,-1,1,1,1] ![2,3,4,1,0] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e39 : g ![-1,0,0,0,1]+g ![-1,0,0,0,1]+g ![-1,-1,0,1,1]+g ![-1,-1,0,1,1]+g ![-2,0,0,1,1]=25 := by
    have h := rec (-1) (-1) 0 0 1
    change g ![0,-1,0,0,1]+g ![-1,0,0,0,1]+g ![-1,-1,1,0,1]+g ![-1,-1,0,1,1]+g ![-1,-1,0,0,2]=25 at h
    rw [canon ![0,-1,0,0,1] ![-1,0,0,0,1] ![1,0,2,3,4] (by decide +kernel) (by decide +kernel),
      canon ![-1,-1,1,0,1] ![-1,-1,0,1,1] ![0,1,3,2,4] (by decide +kernel) (by decide +kernel),
      canon ![-1,-1,0,0,2] ![-2,0,0,1,1] ![3,4,1,2,0] (by decide +kernel) (by decide +kernel)] at h
    exact h
  have e40 : g ![0,0,0,0,0]+g ![-1,0,0,0,1]+g ![-1,0,0,0,1]+g ![-1,0,0,0,1]+g ![-1,0,0,0,1]=25 := by
    have h := rec (-1) 0 0 0 0
    change g ![0,0,0,0,0]+g ![-1,1,0,0,0]+g ![-1,0,1,0,0]+g ![-1,0,0,1,0]+g ![-1,0,0,0,1]=25 at h
    rw [canon ![-1,1,0,0,0] ![-1,0,0,0,1] ![0,4,1,2,3] (by decide +kernel) (by decide +kernel),
      canon ![-1,0,1,0,0] ![-1,0,0,0,1] ![0,1,4,2,3] (by decide +kernel) (by decide +kernel),
      canon ![-1,0,0,1,0] ![-1,0,0,0,1] ![0,1,2,4,3] (by decide +kernel) (by decide +kernel)] at h
    exact h
  apply le_antisymm (hi _)
  linarith only [e0, e1, e2, e3, e4, e9, e10, e12, e13, e14, e15, e18, e20, e21, e22, e23, e26, e27, e29, e30, e32, e35, e36, e38, e39, e40, at_zero, lo ![-4,0,0,0,4], lo ![-2,-1,1,1,1]]
end Five
