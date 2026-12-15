import Eight.QuadKeys

/-! Each link consists of two overlapping quadruples. -/
namespace Eight.Quad
open Masks Rebuild

abbrev Link := Site × Site × Site × Site × Site × Site × Site

def src : Link → Step
  | (x,y,a,_,c,_,_) => (x,y,a,c)
def dst : Link → Step
  | (x,y,_,b,_,d,_) => (x,y,b,d)

def legal (m : Mask) : Link → Bool
  | (x,y,a,b,c,d,e) =>
    edge m x y && edge m x a && edge m y b &&
    decide (Off x y a b c) && decide (Off x y a b d) &&
      (decide (a = b) || (edge m a b && decide (x ≠ b) && decide (y ≠ a) &&
        edge m x c && edge m y d &&
        (edge m c d || (decide (Off x y a b e) && edge m c e && edge m e d))))

variable {P Q : Model} {m : Mask} {root : Step}

theorem legal_pos (h : Drawing P m) (w : Link) (hw : legal m w = true) :
    0 < det P (src w) * det P (dst w) := by
  obtain ⟨x,y,a,b,c,d,e⟩ := w
  simp only [legal,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨xy,xa⟩,yb⟩,u⟩,v⟩,rest⟩ := hw
  rcases rest with rfl | ⟨⟨⟨⟨⟨ab,xb⟩,ya⟩,xc⟩,yd⟩,path⟩
  · exact h.faces xy xa yb u.1 u.2.1 u.2.2.1 v.1 v.2.1 v.2.2.1
  exact h.quads (e := e) xy ab xa yb xb ya u v xc yd (by tauto)

def step (m : Mask) (n : ℕ) (w : Link) :=
  if n.testBit (key (src w)) && legal m w then insert n (dst w) else n

def marks (m : Mask) (root : Step) (W : List Link) :=
  W.foldl (step m) (insert 0 root)

theorem verified (p : Drawing P m) (q : Drawing Q m) (W : List Link) :
    Holds P Q root (marks m root W) := by
  have aux (n : ℕ) (h : Holds P Q root n) : Holds P Q root (W.foldl (step m) n) := by
    induction W generalizing n with
    | nil => exact h
    | cons w ws ih =>
      apply ih
      unfold step
      split
      · rename_i g
        obtain ⟨seen,hw⟩ := (Bool.and_eq_true _ _).mp g
        exact h.add ((same_both (legal_pos p _ hw) (legal_pos q _ hw)).symm.trans (h _ seen))
      exact h
  apply aux
  exact Holds.add (fun t e => by simp at e) Iff.rfl

end Eight.Quad
