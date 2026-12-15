import Eight.BoxCost

/-! Proof-carrying tests. Every constructor preserves soundness for every mask and box. -/
namespace Eight.Checker
open Rebuild Masks

structure Tree where
  run : Mask → Box → Bool
  sound : ∀ {m : Mask} {B : Box} {P : Model}, Valid P B → P.X.RowBounds → P.realizes m →
    run m B = true → False

def ix (n : Nat) : Site := ⟨n%8,Nat.mod_lt _ (by decide)⟩

/-- A five-site test, with indices stored in five base-eight digits. -/
def F (n : Nat) : Tree where
  run m B := test m B (ix (n/4096)) (ix (n/512)) (ix (n/64)) (ix (n/8)) (ix n)
  sound h r p := test_no h r p _ _ _ _ _

def C : Tree where
  run _ B := cost B
  sound h _ _ := cost_no h

/-- Bisect the pair encoded by two base-eight digits, with threshold t/grid. -/
def S (n t : Nat) (lo hi : Tree) : Tree where
  run m B := lo.run m (branch B (ix (n/8)) (ix n) t true) &&
             hi.run m (branch B (ix (n/8)) (ix n) t false)
  sound h r p e := by
    simp only [Bool.and_eq_true] at e
    obtain ⟨l,u⟩ := e
    rcases branch_ok h (ix (n/8)) (ix n) t with a|a
    · exact lo.sound a r p l
    exact hi.sound a r p u

def accepts (m : Mask) (t : Tree) : Bool := t.run m (initial m)

theorem sound {m : Mask} {X : Stationary} (t : Tree) (ok : accepts m t = true)
    (h : X.RowBounds) : ¬ Realizes X m := by
  rintro ⟨σ,p⟩
  have q : (Model.mk X σ).realizes m := p
  exact t.sound (initial_ok h q) h q ok

end Eight.Checker
