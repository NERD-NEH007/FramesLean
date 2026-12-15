import Eight.PlanData

/-! The verified reconstruction plans have exactly the remaining mask rows. -/
namespace Eight.Rebuild
noncomputable section
open Masks

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem covers : plans.map Prod.fst = pendingRows := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem checked : plans.all verifyPlan = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem sizes : (plans.filter (fun t => t.2.1.length == 4)).length = 129 ∧
    (plans.filter (fun t => t.2.1.length == 5)).map (fun t => t.1.1) = [22] := by
  decide +kernel

def Determines (e : Row) (L : List Site) (r : List Step) : Prop :=
  ∀ P Q : Model, P.realizes e.2 → Q.realizes e.2 →
    (∀ i ∈ L, ∀ j ∈ L, edge e.2 i j = false → P.d i j = Q.d i j) →
    P.bits L r = Q.bits L r → ∀ i j, P.d i j = Q.d i j

theorem order_exists (e : Row) (he : e ∈ pendingRows) :
    ∃ (L : List Site) (r : List Step), (e,L,r) ∈ plans ∧
      (if e.1 = 22 then L.length = 5 ∧ r.length = 3 else L.length = 4 ∧ r.length = 4) ∧
      Determines e L r := by
  rw [← covers] at he
  obtain ⟨⟨d,L,r⟩,hd,t⟩ := List.mem_map.mp he
  change d = e at t
  subst d
  have ok := List.all_eq_true.mp checked _ hd
  simp only [verifyPlan,Bool.and_eq_true] at ok
  refine ⟨L,r,hd,?_,?_⟩
  · have count := ok.2
    split <;> rename_i h <;> simpa [h] using count
  intro P Q p q base b
  apply sound p q L r ok.1 _ b
  intro i hi j hj
  cases h : edge e.2 i j with
  | false => exact base i hi j hj h
  | true => exact ((p _ _).mp h).trans ((q _ _).mp h).symm

theorem reconstruction_residual (bad : (4 - Real.sqrt 2)/112 < FramesCeiling.M ℂ 2 8) :
    ∃ X : Stationary, X.StrongScreen ∧ X.Triconnected ∧ 31250/753 < X.S ∧
      X.S < 32+8*Real.sqrt 2 ∧ ¬ X.HasCycle ∧
      (¬ InCatalog X ∨ ∃ e ∈ pendingRows, ∃ (σ : Equiv.Perm Site) (L : List Site) (r : List Step),
        (e,L,r) ∈ plans ∧ (Model.mk X σ).realizes e.2 ∧ Determines e L r) := by
  obtain ⟨X,h,t,l,u,n,c⟩ := triple_residual bad
  refine ⟨X,h,t,l,u,n,?_⟩
  rcases c with out|⟨e,he,σ,eq⟩
  · exact .inl out
  obtain ⟨L,r,hp,_,det⟩ := order_exists e he
  exact .inr ⟨e,he,σ,L,r,hp,eq,det⟩

end
end Eight.Rebuild
