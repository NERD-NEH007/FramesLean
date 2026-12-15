import Eight.Reversal
import Eight.Relabel

/-! Discharge each final graph by separation, determinant signs, or an
explicit match to one of three already specified lists. -/
namespace Eight.Census
open Masks Checker Quad Finset

def apart (m : Mask) (a b : Site) (u : List Site) : Bool :=
  decide (a ≠ b) && decide (u ≠ []) && decide (a ∉ u) && decide (b ∉ u) &&
    decide (∃ j : Site, j ≠ a ∧ j ≠ b ∧ j ∉ u) &&
    u.all fun i => sites.all fun j =>
      decide (j = a ∨ j = b ∨ j ∈ u) || !edge m i j

variable {X : Stationary} {m : Mask} {a b : Site} {u : List Site}

theorem disconnected (t : X.Triconnected) (p : Realizes X m)
    (h : apart m a b u = true) : False := by
  obtain ⟨σ,e⟩ := p
  simp only [apart,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ab,ne⟩,ha⟩,hb⟩,k,ka,kb,ku⟩,no⟩ := h
  let U := u.toFinset.image σ
  have mem (i) : σ i ∈ U ↔ i ∈ u := by simp [U]
  have hu : U.Nonempty := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil u ne
    exact ⟨_,(mem i).mpr hi⟩
  have hv : (insert (σ a) (insert (σ b) U))ᶜ.Nonempty :=
    ⟨σ k,by simp [ka,kb,mem,ku]⟩
  obtain ⟨i,hi,j,hj,c⟩ := t _ _ (σ.injective.ne ab) U hu (mt (mem a).mp ha) (mt (mem b).mp hb) hv
  obtain ⟨x,rfl⟩ := σ.surjective i
  obtain ⟨y,rfl⟩ := σ.surjective j
  have bad := List.all_eq_true.mp (List.all_eq_true.mp no _ ((mem x).mp hi)) y (mem_sites _)
  simp only [Bool.or_eq_true,decide_eq_true_eq,(e _ _).mpr c,Bool.not_true,
    Bool.false_eq_true,or_false] at bad
  exact hj (by simpa only [mem_insert,Equiv.apply_eq_iff_eq,mem] using bad)

abbrev Action := (Site × Site × List Site) ⊕ (Quad.Link × List Hop) ⊕ Unit
abbrev Leaf := ℕ × Mask × ℕ × Action

def allowed := Cap.pending.map Prod.snd ++ exceptional ++ closedRows.map Prod.snd

def checkAction (m : Mask) : Action → Bool
  | .inl (a,b,u) => apart m a b u
  | .inr (.inl (w,ws)) => conflict m w ws
  | .inr (.inr _) => allowed.contains m

def finish (r : Leaf) : Bool :=
  aligns 8 (arc r.1) (edge r.2.1) r.2.2.1 && checkAction r.2.1 r.2.2.2

def Covered (X : Stationary) : Prop :=
  (∃ e ∈ Cap.pending, Realizes X e.2) ∨ ∃ m ∈ exceptional, Realizes X m

theorem allowed_sound (s : X.StrongScreen) (p : Realizes X m)
    (h : m ∈ allowed) : Covered X := by
  simp only [allowed,List.mem_append,List.mem_map] at h
  rcases h with (⟨e,he,rfl⟩|ex)|⟨e,he,rfl⟩
  · exact .inl ⟨e,he,p⟩
  · exact .inr ⟨_,ex,p⟩
  exact (closed_exclusion s.bounds e he p).elim

theorem leaf_sound (s : X.StrongScreen) (t : X.Triconnected) (r : Leaf)
    (p : Placed X 8 (arc r.1)) (ok : finish r = true) : Covered X := by
  obtain ⟨g,m,k,a⟩ := r
  obtain ⟨eq,h⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨σ,l⟩ := p.rename eq
  have sub (i j : Site) := l i j i.isLt j.isLt
  have q : Realizes X m := ⟨σ,sub⟩
  change checkAction m a = true at h
  rcases a with ⟨a,b,u⟩|⟨w,ws⟩|z
  · exact (disconnected t q h).elim
  · have d : Drawing ⟨X,σ⟩ m := ⟨sub,s.toScreen⟩
    exact (impossible d (w := w) (ws := ws) h).elim
  apply allowed_sound s q
  exact List.contains_iff_mem.mp h

end Eight.Census
