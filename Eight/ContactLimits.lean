import Eight.Certified

/-! Consequences of the new row list, conditional only on membership in the catalog
and the earlier structural hypotheses. Counts of edges use ordered pairs. -/
namespace Eight.Checker
open Masks

def degreeSum (e : Row) : Nat :=
  eight fun i => eight fun j => (edge e.2 i j).toNat

def common (e : Row) (a b : Site) : Nat :=
  eight fun i => ((e.2.getD a.val 0 &&& e.2.getD b.val 0).testBit i.val).toNat

def limits (e : Row) : Bool :=
  decide (degreeSum e ≤ 32 ∧ ∀ a b : Site, a ≠ b → common e a b ≤ 4)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem limits_checked : openRows.all limits = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem strata :
    (openRows.filter (fun e => degreeSum e == 24)).length = 2 ∧
    (openRows.filter (fun e => degreeSum e == 26)).length = 11 ∧
    (openRows.filter (fun e => degreeSum e == 28)).length = 40 ∧
    (openRows.filter (fun e => degreeSum e == 30)).length = 48 ∧
    (openRows.filter (fun e => degreeSum e == 32)).length = 22 := by decide +kernel

theorem eight_eq (f : Site → Nat) : eight f = ∑ i, f i := by
  simp only [eight,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

noncomputable section
def Sparse (X : Stationary) : Prop :=
  (∑ i, ∑ j, if X.d i j = 1 then 1 else 0 : Nat) ≤ 32 ∧
    ∀ a b : Site, a ≠ b → (∑ i, if X.d a i = 1 ∧ X.d b i = 1 then 1 else 0 : Nat) ≤ 4

set_option maxHeartbeats 800000 in
theorem sparse_of_row {X : Stationary} {e : Row} (he : e ∈ openRows) (r : Realizes X e.2) :
    Sparse X := by
  obtain ⟨σ,h⟩ := r
  obtain ⟨l,u⟩ := of_decide_eq_true (List.all_eq_true.mp limits_checked _ he)
  have t (b : Bool) : b.toNat = if b = true then 1 else 0 := by cases b <;> rfl
  constructor
  · rw [← Equiv.sum_comp σ (fun i => ∑ j, if X.d i j = 1 then 1 else 0 : Site → Nat)]
    have e' (i : Site) : (∑ j, if X.d (σ i) j = 1 then 1 else 0 : Nat) =
        ∑ j, (edge e.2 i j).toNat := by
      rw [← Equiv.sum_comp σ (fun j => if X.d (σ i) j = 1 then 1 else 0 : Site → Nat)]
      simp only [t,h]
    simp only [e']
    simpa only [degreeSum,eight_eq] using l
  intro x y xy
  obtain ⟨a,rfl⟩ := σ.surjective x
  obtain ⟨b,rfl⟩ := σ.surjective y
  have q := u a b (fun e => xy (congrArg σ e))
  simp only [common,eight_eq,Nat.testBit_and,t,Bool.and_eq_true] at q
  change (∑ i, if edge e.2 a i = true ∧ edge e.2 b i = true then 1 else 0 : Nat) ≤ 4 at q
  rw [← Equiv.sum_comp σ (fun i => if X.d (σ a) i = 1 ∧ X.d (σ b) i = 1 then 1 else 0 : Site → Nat)]
  simpa only [h] using q

theorem sparse_residual (bad : (4-Real.sqrt 2)/112 < FramesCeiling.M ℂ 2 8) :
    ∃ X : Stationary, X.StrongScreen ∧ X.Triconnected ∧ 31250/753 < X.S ∧
      X.S < 32+8*Real.sqrt 2 ∧ ¬ X.HasCycle ∧
      (¬ InCatalog X ∨ (Sparse X ∧ ∃ e ∈ openRows, Realizes X e.2)) := by
  obtain ⟨X,h,t,l,u,n,c⟩ := certified_residual bad
  refine ⟨X,h,t,l,u,n,?_⟩
  rcases c with out|⟨e,he,r⟩
  · exact .inl out
  exact .inr ⟨sparse_of_row he r,e,he,r⟩

end
end Eight.Checker
