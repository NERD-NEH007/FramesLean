import Eight.QuadLink

/-! Test coverage of every star, including every choice at high-degree sites. -/
namespace Eight.Quad
open Masks Rebuild

def sites : List Site := [0,1,2,3,4,5,6,7]

theorem mem_sites (i : Site) : i ∈ sites := by fin_cases i <;> decide

def cover (m : Mask) (n : ℕ) : Bool :=
  sites.all fun i =>
    let l := sites.filter (edge m i)
    l.all fun a => l.all fun b => if a < b then
      l.all fun c => if b < c then n.testBit (key (i,a,b,c)) else true
      else true

variable {P Q : Model} {m : Mask} {root : Step} {n : ℕ}

theorem in_order (ok : cover m n = true) (h : Holds P Q root n)
    {i a b c : Site} (ab : a < b) (bc : b < c)
    (ia : edge m i a = true) (ib : edge m i b = true) (ic : edge m i c = true) :
    Same P Q (i,a,b,c) ↔ Same P Q root := by
  have row := List.all_eq_true.mp ok i (mem_sites _)
  have ha := List.all_eq_true.mp row a (List.mem_filter.mpr ⟨mem_sites _,ia⟩)
  have hb := List.all_eq_true.mp ha b (List.mem_filter.mpr ⟨mem_sites _,ib⟩)
  rw [if_pos ab] at hb
  have hc := List.all_eq_true.mp hb c (List.mem_filter.mpr ⟨mem_sites _,ic⟩)
  rw [if_pos bc] at hc
  exact h _ hc

theorem any_order (ok : cover m n = true) (h : Holds P Q root n)
    {t : Step} (st : StarAt m t) : Same P Q t ↔ Same P Q root := by
  obtain ⟨i,a,b,c⟩ := t
  obtain ⟨⟨ab,ac,bc⟩,ia,ib,ic⟩ := st
  change a ≠ b at ab
  change a ≠ c at ac
  change b ≠ c at bc
  rcases ab.lt_or_gt with u|u
  · rcases bc.lt_or_gt with v|v
    · exact in_order ok h u v ia ib ic
    rcases ac.lt_or_gt with g|g
    · exact same₃.trans (in_order ok h g v ia ic ib)
    exact same₃.trans (same₂.trans (in_order ok h g u ic ia ib))
  rcases ac.lt_or_gt with v|v
  · exact same₂.trans (in_order ok h u v ib ia ic)
  rcases bc.lt_or_gt with g|g
  · exact same₂.trans (same₃.trans (in_order ok h g v ib ic ia))
  exact same₂.trans (same₃.trans (same₂.trans (in_order ok h g u ic ib ia)))

abbrev Cert := Row × Step × List Link

def checkCert (e : Cert) : Bool := cover e.1.2 (marks e.1.2 e.2.1 e.2.2)

theorem sound (e : Cert) (ok : checkCert e = true) (p : Drawing P e.1.2)
    (q : Drawing Q e.1.2) : Relative P Q e.1.2 := by
  apply relative_of_same p q
  intro t u ht hu
  have v := verified (root := e.2.1) p q e.2.2
  exact (any_order ok v ht).trans (any_order ok v hu).symm

end Eight.Quad
