import Eight.DualData

/-! An explicit neighborhood where stationarity forces the entire antiprism pattern. -/
namespace Eight.StressDual
noncomputable section
open Rebuild Matrix FramesCeiling CeilingProof

def ideal (k : Site) : ℝ :=
  ![0,1,1,1 + Real.sqrt 2,2,1 + Real.sqrt 2,1,1] k

def Near (P : Model) : Prop := ∀ i j, |P.d i j - ideal (j-i)| ≤ 1/5

theorem near_box {P : Model} (h : Near P) : Box P := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have rt := Real.sqrt_nonneg 2
  have v : 7/5 ≤ Real.sqrt 2 := by nlinarith only [sq,rt]
  have w : Real.sqrt 2 ≤ 71/50 := by nlinarith only [sq,rt]
  have step (k : Site) (ne : k ≠ 0) (x : ℝ) (lo : 1 ≤ x) (p : |x-ideal k| ≤ 1/5) :
      (bot k:ℝ) ≤ 100*x ∧ 100*x ≤ (top k:ℝ) := by
    rw [abs_le] at p
    fin_cases k <;> try contradiction
    all_goals norm_num [ideal,bot,top] at p ⊢
    all_goals constructor <;>
      linarith
  intro i j
  by_cases f : j = i
  · subst j
    norm_num [P.self,bot,top]
  exact step (j-i) (sub_ne_zero.mpr f) _ (P.X.floor _ _ (P.order.injective.ne (Ne.symm f))) (h i j)

theorem positive_cycle {P : Model} (h : Box P) (i : Site) :
    0 < P.X.a (P.order i) (P.order (i+1)) ∧ 0 < P.X.a (P.order i) (P.order (i+2)) := by
  let Q : Model := ⟨P.X,(Equiv.addLeft i).trans P.order⟩
  have b : Box Q := by
    intro a b
    have g := h (i+a) (i+b)
    rw [add_sub_add_left_eq_sub] at g
    exact g
  have l := force b dual1 1 pass1
  have r := force b dual2 2 pass2
  change 0 < P.X.a (P.order (i+0)) (P.order (i+1)) at l
  change 0 < P.X.a (P.order (i+0)) (P.order (i+2)) at r
  rw [add_zero] at l r
  exact ⟨l,r⟩

theorem contacts {P : Model} (h : Box P) (i : Site) :
    P.d i (i+1) = 1 ∧ P.d i (i+2) = 1 :=
  ⟨P.X.contact _ _ (positive_cycle h i).1.ne',P.X.contact _ _ (positive_cycle h i).2.ne'⟩

theorem away {X : Stationary} (n : ¬ X.HasCycle) (σ : Equiv.Perm Site) :
    ∃ i j, 1/5 < |X.d (σ i) (σ j) - ideal (j-i)| := by
  by_contra! bad
  have h : Near ⟨X,σ⟩ := bad
  exact n ⟨σ,contacts (near_box h)⟩

theorem isolated_matrix (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) (σ : Equiv.Perm Site)
    (h : ∀ i j, |minor F (σ i) (σ j) / M ℂ 2 8 - ideal (j-i)| ≤ 1/5) :
    M ℂ 2 8 = (4-Real.sqrt 2)/112 ∧
      ∀ i, minor F (σ i) (σ (i+1)) = M ℂ 2 8 ∧ minor F (σ i) (σ (i+2)) = M ℂ 2 8 := by
  obtain ⟨X,_,eq⟩ := stationary_of_matrix F hf hm
  unfold opt at eq
  have p : 0 < M ℂ 2 8 := opt_pos
  have g : Near ⟨X,σ⟩ := by
    intro i j
    have u := h i j
    rw [← eq,mul_div_cancel_right₀ _ p.ne'] at u
    exact u
  have u (i : Site) : minor F (σ i) (σ (i+1)) = M ℂ 2 8 ∧
      minor F (σ i) (σ (i+2)) = M ℂ 2 8 := by
    have e : X.d (σ i) (σ (i+1)) = 1 ∧ X.d (σ i) (σ (i+2)) = 1 := contacts (near_box g) i
    rw [← eq,← eq,e.1,e.2,one_mul]
    exact ⟨rfl,rfl⟩
  exact ⟨global_iff.mpr ⟨F,hf,hm,σ,u⟩,u⟩

theorem isolated_residual (bad : (4-Real.sqrt 2)/112 < M ℂ 2 8) :
    ∃ X : Stationary, X.StrongScreen ∧ X.Triconnected ∧ 31250/753 < X.S ∧
      X.S < 32+8*Real.sqrt 2 ∧ ¬ X.HasCycle ∧
      (∀ σ : Equiv.Perm Site, ∃ i j, 1/5 < |X.d (σ i) (σ j) - ideal (j-i)|) ∧
      (¬ Masks.InCatalog X ∨ (Checker.Sparse X ∧ ∃ e ∈ Rim.pending, Masks.Realizes X e.2)) := by
  obtain ⟨X,h,t,l,u,n,c⟩ := Rim.residual bad
  exact ⟨X,h,t,l,u,n,away n,c⟩

end
end Eight.StressDual
