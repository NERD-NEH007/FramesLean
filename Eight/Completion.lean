import Eight.SeedData

/-! Reconstruction bounds stated for the original squared minors. -/
namespace Eight.Seed
noncomputable section
open Masks Rebuild Matrix FramesCeiling CeilingProof

theorem fixed_plan (e : Row) (he : e ∈ fixed) :
    ∃ L : List Site, L.length = 4 ∧ L.Nodup ∧ Fixes e L := by
  have mem : e ∈ Rim.pending := (List.mem_filter.mp (List.mem_filter.mp he).1).1
  rw [← identify.1] at he
  obtain ⟨⟨r,t,w⟩,h,re⟩ := List.mem_map.mp he
  change r = e at re
  subst r
  refine ⟨base t,rfl,?_,sound _ mem (List.all_eq_true.mp passed _ h)⟩
  have check : records.all (fun v => decide (base v.2.1).Nodup) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check _ h)

def Fits (e : Row) (F : Mat 2 8) (σ : Equiv.Perm Site) : Prop :=
  F * Fᴴ = 1 ∧ minDet F (by decide) = M ℂ 2 8 ∧
  ∀ i j, edge e.2 i j = true ↔ minor F (σ i) (σ j) = M ℂ 2 8

def Reads (F : Mat 2 8) (σ : Equiv.Perm Site) (P : Model) : Prop :=
  ∀ i j, P.d i j * M ℂ 2 8 = minor F (σ i) (σ j)

variable {e : Row} {F G : Mat 2 8} {σ τ : Equiv.Perm Site} {P Q : Model}

theorem Fits.witness (h : Fits e F σ) :
    ∃ P : Model, P.realizes e.2 ∧ P.X.Screen ∧ Reads F σ P := by
  obtain ⟨X,_,eq,s⟩ := strong_structure F h.1 h.2.1
  refine ⟨⟨X,σ⟩,?_,s.toScreen,fun i j => eq _ _⟩
  intro i j
  rw [h.2.2,← eq]
  have p : 0 < M ℂ 2 8 := opt_pos
  exact ⟨fun k => mul_right_cancel₀ p.ne' (k.trans (one_mul _).symm),fun k => by change X.d (σ i) (σ j) = 1 at k; rw [k,one_mul]⟩

theorem Reads.iff (p : Reads F σ P) (q : Reads G τ Q) (i j : Site) :
    P.d i j = Q.d i j ↔ minor F (σ i) (σ j) = minor G (τ i) (τ j) := by
  rw [← p,← q]
  have g : 0 < M ℂ 2 8 := opt_pos
  exact ⟨fun h => congrArg (· * M ℂ 2 8) h,mul_right_cancel₀ g.ne'⟩

theorem unique_matrix (e : Row) (he : e ∈ fixed) :
    ∃ L : List Site, L.length = 4 ∧ L.Nodup ∧
      ∀ F G : Mat 2 8, ∀ σ τ : Equiv.Perm Site, Fits e F σ → Fits e G τ →
        (∀ i ∈ L, ∀ j ∈ L, edge e.2 i j = false →
          minor F (σ i) (σ j) = minor G (τ i) (τ j)) →
        ∀ i j, minor F (σ i) (σ j) = minor G (τ i) (τ j) := by
  obtain ⟨L,l,n,t⟩ := fixed_plan e he
  refine ⟨L,l,n,?_⟩
  intro F G σ τ f g agree i j
  obtain ⟨P,p,s,u⟩ := f.witness
  obtain ⟨Q,q,w,v⟩ := g.witness
  exact (u.iff v i j).mp (t P Q p q s w
    (fun a ha b hb r => (u.iff v a b).mpr (agree a ha b hb r)) i j)

theorem two_matrix (e : Row) (he : e ∈ Cap.pending) :
    ∃ L : List Site, L.length = (if e.1 = 22 then 5 else 4) ∧
      ∀ F : Fin 3 → Mat 2 8, ∀ σ : Fin 3 → Equiv.Perm Site, (∀ t, Fits e (F t) (σ t)) →
        (∀ u v, ∀ i ∈ L, ∀ j ∈ L, edge e.2 i j = false →
          minor (F u) (σ u i) (σ u j) = minor (F v) (σ v i) (σ v j)) →
        ∃ u v, u ≠ v ∧ ∀ i j, minor (F u) (σ u i) (σ u j) = minor (F v) (σ v i) (σ v j) := by
  obtain ⟨L,r,_,size,force⟩ := Quad.pending e (List.mem_filter.mp he).1
  refine ⟨L,?_,?_⟩
  · split at size <;> rename_i h <;> simpa only [h,if_true,if_false] using size.1
  intro F σ fits agree
  have w := fun t => (fits t).witness
  choose P hp hs hr using w
  let bit := fun i => (P i).firstFlag L r
  have pair : ∃ u v, u ≠ v ∧ bit u = bit v := by
    by_cases a : bit 0 = bit 1
    · exact ⟨0,1,by decide,a⟩
    by_cases b : bit 0 = bit 2
    · exact ⟨0,2,by decide,b⟩
    exact ⟨1,2,by decide,by cases h : bit 0 <;> cases j : bit 1 <;> cases k : bit 2 <;>
      simp_all only [Bool.false_eq_true,Bool.true_eq_false,not_true_eq_false]⟩
  obtain ⟨u,v,ne,h⟩ := pair
  refine ⟨u,v,ne,?_⟩
  intro i j
  exact ((hr u).iff (hr v) i j).mp (force _ _ (hp u) (hp v) (hs u) (hs v)
    (fun a ha b hb r => ((hr u).iff (hr v) a b).mpr (agree u v a ha b hb r)) h i j)

end
end Eight.Seed
