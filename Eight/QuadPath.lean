import Eight.QuadSign

/-! Moving a sign along a path disjoint from a contact quadrilateral. -/
namespace Eight.Quad
noncomputable section
open Rim Rebuild Masks

def pt (P : Model) (i : Site) := P.X.p (P.order i)
def side (P : Model) (x y a b z : Site) : Prop :=
  ∃ L : Form, Support (pt P x) (pt P y) (pt P a) (pt P b) (pt P z) L ∧
    0 < test (pt P x) (pt P y) (pt P a) (pt P b) L (pt P z)

def Off (x y a b z : Site) := z ≠ x ∧ z ≠ y ∧ z ≠ a ∧ z ≠ b

instance (x y a b z : Site) : Decidable (Off x y a b z) := by unfold Off; infer_instance

structure Drawing (P : Model) (m : Mask) : Prop where
  read : P.realizes m
  screen : P.X.Screen

variable {P : Model} {m : Mask} {x y a b c d e : Site}

theorem Drawing.edge_form (h : Drawing P m) (ij : edge m x y = true) :
    ∃ L : Form, L (pt P x) = 0 ∧ L (pt P y) = 0 ∧
      ∀ t, t ≠ x → t ≠ y → 0 < L (pt P t) := by
  obtain ⟨L,l,g⟩ := h.screen.edges _ _ ((h.read _ _).mp ij)
  exact ⟨L,l _ (by simp),l _ (by simp),fun t u v => g (P.order t) (by simp [u,v])⟩

theorem Drawing.ne (h : Drawing P m) (e : edge m x y = true) : x ≠ y := by
  rintro rfl
  have t := (h.read _ _).mp e
  rw [P.self] at t
  norm_num at t

theorem Drawing.square (h : Drawing P m)
    (xy : edge m x y = true) (ab : edge m a b = true)
    (xa : edge m x a = true) (yb : edge m y b = true) (xb : x ≠ b) (ya : y ≠ a) :
    ∃ S : Square (pt P x) (pt P y) (pt P a) (pt P b),
      ∀ z, Off x y a b z → Outside S (pt P z) := by
  obtain ⟨U,ux,uy,u⟩ := h.edge_form xy
  obtain ⟨V,va,vb,v⟩ := h.edge_form ab
  obtain ⟨W,wx,wa,w⟩ := h.edge_form xa
  obtain ⟨T,ty,tb,t⟩ := h.edge_form yb
  refine ⟨⟨⟨U,ux,uy,u _ (h.ne xa).symm ya.symm,u _ xb.symm (h.ne yb).symm⟩,
    ⟨V,va,vb,v _ (h.ne xa) xb,v _ ya (h.ne yb)⟩,
    ⟨W,wx,wa,w _ (h.ne xy).symm ya,w _ xb.symm (h.ne ab).symm⟩,
    ⟨T,ty,tb,t _ (h.ne xy) xb,t _ ya.symm (h.ne ab)⟩⟩,?_⟩
  rintro z ⟨zx,zy,za,zb⟩
  exact ⟨u _ zx zy,v _ za zb,w _ zx za,t _ zy zb⟩

variable {S : Square (pt P x) (pt P y) (pt P a) (pt P b)}

theorem read_side (o : Outside S (pt P c)) {L : Form}
    (p : Support (pt P x) (pt P y) (pt P a) (pt P b) (pt P c) L) :
    side P x y a b c ↔ 0 < test (pt P x) (pt P y) (pt P a) (pt P b) L (pt P c) :=
  ⟨fun ⟨_,q,j⟩ => (fixed_point o q p).mp j,fun j => ⟨L,p,j⟩⟩

theorem hop (h : Drawing P m) (o : ∀ z, Off x y a b z → Outside S (pt P z))
    (u : Off x y a b c) (v : Off x y a b d) (cd : edge m c d = true) :
    side P x y a b c ↔ side P x y a b d := by
  obtain ⟨L,lc,ld,l⟩ := h.edge_form cd
  have lx := (l x u.1.symm v.1.symm).le
  have ly := (l y u.2.1.symm v.2.1.symm).le
  have la := l a u.2.2.1.symm v.2.2.1.symm
  have lb := l b u.2.2.2.symm v.2.2.2.symm
  have p : Support (pt P x) (pt P y) (pt P a) (pt P b) (pt P c) L := ⟨lx,ly,la,lb,lc⟩
  have q : Support (pt P x) (pt P y) (pt P a) (pt P b) (pt P d) L := ⟨lx,ly,la,lb,ld⟩
  exact (read_side (o _ u) p).trans ((fixed_form (o _ u) (o _ v) p q).trans (read_side (o _ v) q).symm)

def sign (P : Model) (x y a c : Site) :=
  0 < vol (pt P x) (pt P y) (pt P a) (pt P c)

theorem quadrilateral (h : Drawing P m)
    (xy : edge m x y = true) (ab : edge m a b = true)
    (xa : edge m x a = true) (yb : edge m y b = true) (xb : x ≠ b) (ya : y ≠ a)
    (u : Off x y a b c) (v : Off x y a b d)
    (xc : edge m x c = true) (yd : edge m y d = true)
    (path : edge m c d = true ∨ (Off x y a b e ∧ edge m c e = true ∧ edge m e d = true)) :
    sign P x y a c ↔ sign P x y b d := by
  obtain ⟨S,o⟩ := h.square xy ab xa yb xb ya
  have mid : side P x y a b c ↔ side P x y a b d := by
    rcases path with step|⟨g,i,j⟩
    · exact hop h o u v step
    exact (hop h o u g i).trans (hop h o g v j)
  obtain ⟨L,lx,lc,l⟩ := h.edge_form xc
  obtain ⟨M,my,md,r⟩ := h.edge_form yd
  have p : Support (pt P x) (pt P y) (pt P a) (pt P b) (pt P c) L :=
    ⟨lx.ge,(l y (h.ne xy).symm u.2.1.symm).le,l _ (h.ne xa).symm u.2.2.1.symm,
      l _ xb.symm u.2.2.2.symm,lc⟩
  have q : Support (pt P x) (pt P y) (pt P a) (pt P b) (pt P d) M :=
    ⟨(r x (h.ne xy) v.1.symm).le,my.ge,r _ ya.symm v.2.2.1.symm,
      r _ (h.ne yb).symm v.2.2.2.symm,md⟩
  rw [read_side (o _ u) p,read_side (o _ v) q,start p lx,finish q my,
    mul_pos_iff_of_pos_left p.lb,mul_pos_iff_of_pos_left q.la] at mid
  exact mid

theorem triangle (h : Drawing P m) (xy : edge m x y = true)
    (xa : edge m x a = true) (ya : edge m y a = true)
    (cx : c ≠ x) (cy : c ≠ y) (ca : c ≠ a) (dx : d ≠ x) (dy : d ≠ y) (da : d ≠ a) :
    sign P x y a c ↔ sign P x y a d := by
  have t := h.screen.bounds.same ((h.read _ _).mp xy) ((h.read _ _).mp xa)
    ((h.read _ _).mp ya) (P.order.injective.ne cx) (P.order.injective.ne cy)
    (P.order.injective.ne ca) (P.order.injective.ne dx) (P.order.injective.ne dy)
    (P.order.injective.ne da)
  unfold sign pt
  unfold Stationary.ht heightAt at t
  rcases mul_pos_iff.mp t with v|v <;> constructor <;> intro hk <;> linarith only [v.1,v.2,hk]

end
end Eight.Quad
