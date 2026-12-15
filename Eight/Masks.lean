import Eight.StrongScreen

/-! Soundness of a finite mask witness. The exact graph is taken up to a permutation. -/
namespace Eight.Masks
noncomputable section

abbrev Mask := List Nat
abbrev Row := Nat × Mask
abbrev Entry := Row × Site × Site × Site × Site

def edge (m : Mask) (i j : Site) := (m.getD i.val 0).testBit j.val

def Realizes (X : Stationary) (m : Mask) : Prop :=
  ∃ σ : Equiv.Perm Site, ∀ i j, edge m i j = true ↔ X.d (σ i) (σ j) = 1

def verify (e : Entry) : Bool :=
  let m := e.1.2
  let (x,y,a,b) := e.2
  decide (a ≠ b) && edge m x y && edge m x a && edge m x b && edge m y a && edge m y b &&
    decide (∀ k, edge m x k = true → k = y ∨ k = a ∨ k = b) &&
    decide (∀ k, edge m y k = true → k = x ∨ k = a ∨ k = b)

theorem sound {X : Stationary} (h : X.StrongScreen) (e : Entry) (ok : verify e = true) :
    ¬ Realizes X e.1.2 := by
  obtain ⟨⟨n,m⟩,x,y,a,b⟩ := e
  rintro ⟨σ,eq⟩
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨ab,xy⟩,xa⟩,xb⟩,ya⟩,yb⟩,left⟩,right⟩ := ok
  apply h.no_diamond (σ x) (σ y) (σ a) (σ b)
  refine ⟨(eq _ _).mp xy,(eq _ _).mp xa,(eq _ _).mp xb,(eq _ _).mp ya,(eq _ _).mp yb,
    σ.injective.ne ab,?_,?_⟩
  · intro k
    obtain ⟨j,rfl⟩ := σ.surjective k
    intro hj
    simpa only [Equiv.apply_eq_iff_eq] using left j ((eq _ _).mpr hj)
  · intro k
    obtain ⟨j,rfl⟩ := σ.surjective k
    intro hj
    simpa only [Equiv.apply_eq_iff_eq] using right j ((eq _ _).mpr hj)

def cycleOrder : Site → Site := ![0,2,4,6,1,3,5,7]
def cycleInv : Site → Site := ![0,4,1,5,2,6,3,7]
def cyclePerm : Equiv.Perm Site where
  toFun := cycleOrder
  invFun := cycleInv
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def verifyCycle (m : Mask) : Bool := decide (∀ i : Site,
  edge m (cycleOrder i) (cycleOrder (i+1)) = true ∧
  edge m (cycleOrder i) (cycleOrder (i+2)) = true)

theorem cycle_sound {X : Stationary} {m : Mask} (ok : verifyCycle m = true) (h : Realizes X m) :
    X.HasCycle := by
  obtain ⟨σ,eq⟩ := h
  have t := of_decide_eq_true ok
  refine ⟨cyclePerm.trans σ,?_⟩
  intro i
  exact ⟨(eq _ _).mp (t i).1,(eq _ _).mp (t i).2⟩

end
end Eight.Masks
