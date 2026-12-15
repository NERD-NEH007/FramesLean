import Eight.Completion

/-! Induced prefixes. The order of the sites may be changed between stages. -/
namespace Eight.Census
open Masks Quad Checker Finset

abbrev Bits := Site → Site → Bool
def arc (g : ℕ) (i j : Site) := g.testBit (8*i.val+j.val)
def grow (k g w : ℕ) (i j : Site) :=
  if i.val = k then if j.val = k then false else w.testBit j.val
  else if j.val = k then w.testBit i.val else arc g i j

def Placed (X : Stationary) (n : ℕ) (f : Bits) : Prop :=
  ∃ σ : Equiv.Perm Site, ∀ i j : Site, i.val < n → j.val < n →
    (f i j = true ↔ X.d (σ i) (σ j) = 1)

def Front (X : Stationary) (n : ℕ) (gs : List ℕ) : Prop :=
  ∃ g ∈ gs, Placed X n (arc g)

theorem start (X : Stationary) : Front X 0 [0] :=
  ⟨0,by simp,Equiv.refl _,fun i _ h => False.elim (Nat.not_lt_zero i.val h)⟩

theorem encode (f : ℕ → Prop) (k : ℕ) :
    ∃ w < 2^k, ∀ j < k, w.testBit j = true ↔ f j := by
  classical
  induction k with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ k ih =>
    obtain ⟨w,l,e⟩ := ih
    have v : w.testBit k = false := Nat.testBit_lt_two_pow l
    by_cases h : f k
    · refine ⟨w + 2^k,by rw [pow_succ]; omega,?_⟩
      intro j hj
      rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl|s
      · simp [Nat.testBit_two_pow_add_eq,v,h,add_comm w]
      rw [add_comm w, Nat.testBit_two_pow_add_gt s]
      exact e j s
    refine ⟨w,by rw [pow_succ]; omega,?_⟩
    intro j hj
    rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl|s
    · simp [v,h]
    exact e j s

variable {X : Stationary} {k n g : ℕ} {f : Bits}

theorem Placed.next (h : Placed X k (arc g)) (hk : k < 8) :
    ∃ w < 2^k, Placed X (k+1) (grow k g w) := by
  obtain ⟨σ,p⟩ := h
  let a : Site := ⟨k,hk⟩
  obtain ⟨w,l,e⟩ := encode (fun j => X.d (σ a) (σ (Fin.ofNat 8 j)) = 1) k
  have eq (i : Site) (hi : i.val < k) : w.testBit i.val = true ↔ X.d (σ a) (σ i) = 1 := by
    simpa using e i.val hi
  refine ⟨w,l,σ,?_⟩
  intro i j hi hj
  by_cases u : i.val = k
  · have eqi : i = a := Fin.ext u
    rw [grow,if_pos u,eqi]
    split
    · rename_i s
      rw [show j = a from Fin.ext s,X.diag]
      simp
    exact eq _ (by omega)
  rw [grow,if_neg u]
  split
  · rename_i s
    rw [show j = a from Fin.ext s,X.ds]
    exact eq _ (by omega)
  exact p _ _ (by omega) (by omega)

def count (f : Bits) (n : ℕ) (i : Site) :=
  eight fun j => if j.val < n then (f i j).toNat else 0

def invalid (n : ℕ) (f : Bits) (i : Site) :=
  decide (i.val < n ∧ (count f n i + 5 < n ∨ 5 < count f n i))

theorem Placed.degree (h : Placed X n f) (s : X.StrongScreen)
    (hn : n ≤ 8) (i : Site) (bad : invalid n f i = true) : False := by
  obtain ⟨σ,p⟩ := h
  obtain ⟨hi,wrong⟩ := of_decide_eq_true bad
  let g (j : Site) : ℕ := if X.d (σ i) (σ j) = 1 then 1 else 0
  let l (j : Site) := if j.val < n then (f i j).toNat else 0
  let d (j : Site) : ℕ := if j.val < n then 0 else 1
  have mass : (∑ j, g j) = (univ.filter fun j => X.d (σ i) j = 1).card := by
    rw [show (∑ j, g j) = _ from Equiv.sum_comp σ
      (fun j => if X.d (σ i) j = 1 then 1 else 0 : Site → ℕ)]
    simp
  have lo : 3 ≤ ∑ j, g j := by
    obtain ⟨a,b,c,ab,ac,bc,ia,ib,ic⟩ := s.three (σ i)
    rw [mass]
    have sub : ({a,b,c} : Finset Site) ⊆ univ.filter fun j => X.d (σ i) j = 1 := by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> simp [ia,ib,ic]
    simpa [ab,ac,bc] using card_le_card sub
  have hi' : ∑ j, g j ≤ 5 := mass ▸ s.degree_cap _
  have bounds (j : Site) : l j ≤ g j ∧ g j ≤ l j + d j := by
    by_cases hj : j.val < n
    · have eq (b : Bool) : b.toNat = if b = true then 1 else 0 := by cases b <;> rfl
      simp [l,d,g,hj,eq,p _ _ hi hj]
    simp [l,d,g,hj]
    split <;> decide
  have dsum : (∑ j, d j) = 8-n := by
    rw [← eight_eq]
    unfold d
    interval_cases n <;> rfl
  have a : ∑ j, l j ≤ ∑ j, g j := sum_le_sum fun j _ => (bounds j).1
  have b : ∑ j, g j ≤ ∑ j, (l j + d j) := sum_le_sum fun j _ => (bounds j).2
  rw [sum_add_distrib,dsum] at b
  rw [count,eight_eq] at wrong
  change (∑ j, l j) + 5 < n ∨ 5 < ∑ j, l j at wrong
  omega

end Eight.Census
