import Eight.Intrinsic
import Eight.TwinPair

/-! The complete bipartite links between consecutive pairs of a four-pair path
cannot all be contacts. -/
namespace Eight.Twin
noncomputable section
open Stationary
variable {X : Stationary} {i j a b u v c d : Site}

def bill (X : Stationary) (i j a b u v c d : Site) :=
  X.d i j + X.d a b + X.d u v + X.d c d +
    (X.d i a + X.d i b + X.d j a + X.d j b) +
    (X.d a u + X.d a v + X.d b u + X.d b v) +
    (X.d i c + X.d i d + X.d j c + X.d j d) +
    (X.d i u + X.d j u) + (X.d i v + X.d j v) +
    (X.d a c + X.d b c) + (X.d a d + X.d b d) +
    (X.d u c + X.d u d + X.d v c + X.d v d)

theorem row_eight (σ : Equiv.Perm Site) (f : Site → ℝ) :
    (∑ k, f k) = f (σ 0)+f (σ 1)+f (σ 2)+f (σ 3)+f (σ 4)+f (σ 5)+f (σ 6)+f (σ 7) := by
  rw [← Equiv.sum_comp σ f]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

theorem total (X : Stationary) (σ : Equiv.Perm Site) :
    bill X (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) = X.S := by
  have t := X.total
  simp only [row_eight σ,← X.rows,X.diag] at t
  unfold bill
  simp only [X.ds (σ 1) (σ 0),X.ds (σ 2) (σ 0),X.ds (σ 2) (σ 1),
    X.ds (σ 3) (σ 0),X.ds (σ 3) (σ 1),X.ds (σ 3) (σ 2),
    X.ds (σ 4) (σ 0),X.ds (σ 4) (σ 1),X.ds (σ 4) (σ 2),X.ds (σ 4) (σ 3),
    X.ds (σ 5) (σ 0),X.ds (σ 5) (σ 1),X.ds (σ 5) (σ 2),X.ds (σ 5) (σ 3),X.ds (σ 5) (σ 4),
    X.ds (σ 6) (σ 0),X.ds (σ 6) (σ 1),X.ds (σ 6) (σ 2),X.ds (σ 6) (σ 3),
    X.ds (σ 6) (σ 4),X.ds (σ 6) (σ 5),X.ds (σ 7) (σ 0),X.ds (σ 7) (σ 1),
    X.ds (σ 7) (σ 2),X.ds (σ 7) (σ 3),X.ds (σ 7) (σ 4),X.ds (σ 7) (σ 5),X.ds (σ 7) (σ 6)] at t
  linarith only [t]

theorem block (h : Fork X i j a b u v) (g : Fork X a b i j c d)
    (cost : bill X i j a b u v c d = X.S) (r : ℝ) (rp : 0 < r)
    (rs : r^2 = 4-X.d i j*X.d a b) : False := by
  have ph := X.intrinsic
  have rt : r^2 = 4-X.d a b*X.d i j := by rw [mul_comm (X.d a b),rs]
  have pc := g.cap ph
  have qc := h.cap ph
  have bound := envelope (h.estimate ph pc rp rs) (g.estimate ph qc rp rt) rp.le rs
  obtain ⟨z,H⟩ := ph i j
  obtain ⟨w,W⟩ := ph a b
  have eqC := (g.align g.fst W qc rp.le rt).1
  have eqD := (g.align g.snd W qc rp.le rt).1
  unfold bill at cost
  rw [h.ia,h.ib,h.ja,h.jb,h.fst.au,h.snd.au,h.fst.bu,h.snd.bu,
    g.fst.au,g.snd.au,g.fst.bu,g.snd.bu,
    (h.align h.fst H pc rp.le rs).1,(h.align h.snd H pc rp.le rs).1,eqC,eqD,
    h.cross h.fst g.fst H pc rp rs eqC,h.cross h.fst g.snd H pc rp rs eqD,
    h.cross h.snd g.fst H pc rp rs eqC,h.cross h.snd g.snd H pc rp rs eqD] at cost
  unfold span at bound
  linarith only [X.upper,bound,cost,X.floor _ _ h.uv,X.floor _ _ g.uv]

def Links (E : Site → Site → Prop) : Prop :=
  E 0 2 ∧ E 0 3 ∧ E 1 2 ∧ E 1 3 ∧ E 2 4 ∧ E 2 5 ∧ E 3 4 ∧ E 3 5 ∧
  E 0 6 ∧ E 0 7 ∧ E 1 6 ∧ E 1 7

theorem Links.map {E F : Site → Site → Prop} (h : Links E)
    (m : ∀ i j, E i j → F i j) : Links F := by
  obtain ⟨a,b,c,d,e,f,g,h,j,k,l,t⟩ := h
  exact ⟨m _ _ a,m _ _ b,m _ _ c,m _ _ d,m _ _ e,m _ _ f,m _ _ g,m _ _ h,
    m _ _ j,m _ _ k,m _ _ l,m _ _ t⟩

theorem forbidden (s : X.Screen) (σ : Equiv.Perm Site) :
    ¬ Links (fun i j => X.d (σ i) (σ j) = 1) := by
  rintro ⟨ia,ib,ja,jb,au,av,bu,bv,ic,id',jc,jd⟩
  have ne {i j : Site} (n : i ≠ j) := σ.injective.ne n
  have h : Fork X (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) :=
    ⟨⟨ne (by decide),ne (by decide),ia,ib,ja,jb⟩,⟨ne (by decide),ne (by decide),au,bu⟩,
      ⟨ne (by decide),ne (by decide),av,bv⟩,ne (by decide)⟩
  have g : Fork X (σ 2) (σ 3) (σ 0) (σ 1) (σ 6) (σ 7) :=
    ⟨h.toCore.flip,⟨ne (by decide),ne (by decide),ic,jc⟩,
      ⟨ne (by decide),ne (by decide),id',jd⟩,ne (by decide)⟩
  have ph := X.intrinsic
  obtain ⟨z,H⟩ := ph (σ 0) (σ 1)
  let r := Real.sqrt (4-X.d (σ 0) (σ 1)*X.d (σ 2) (σ 3))
  have rs : r^2 = 4-X.d (σ 0) (σ 1)*X.d (σ 2) (σ 3) :=
    Real.sq_sqrt ((h.toCore.sum H) ▸ Polar.positive _)
  have rl : 0 ≤ r := Real.sqrt_nonneg _
  rcases rl.eq_or_lt with deg|pos
  · have hit {k : Site} (e : End X (σ 0) (σ 1) (σ 2) (σ 3) k) :
        X.d (σ 0) k = 1 ∧ X.d (σ 1) k = 1 := by
      have t := (h.align e H (g.cap ph) rl rs).1
      rw [← deg] at t
      constructor <;> linarith only [t,g.cap ph,X.floor _ _ e.iu,X.floor _ _ e.ju]
    obtain ⟨k,ki,kj,bad⟩ := s.no_six _ _ h.ij
    obtain ⟨l,rfl⟩ := σ.surjective k
    obtain ⟨i4,j4⟩ := hit h.fst
    obtain ⟨i5,j5⟩ := hit h.snd
    have enum : ∀ x : Site, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 := by decide
    rcases enum l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ki rfl
    · exact kj rfl
    all_goals simp only [ia,ib,ja,jb,ic,id',jc,jd,i4,j4,i5,j5,lt_self_iff_false,or_self] at bad
  exact block h g (total X σ) r pos rs

end
end Eight.Twin
