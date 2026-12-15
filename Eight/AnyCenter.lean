import Eight.Coverage

/-! The center of a star may be an old site. Noncontact entries needed
by the three-anchor step can be supplied as input readings. -/
namespace Eight.Pivot
noncomputable section
open Quad Rebuild Masks

variable {P Q : Model} {t u v : Step} {e : Row} {L : List Site}

theorem linked (he : e ∈ Rim.pending) (p : Drawing P e.2) (q : Drawing Q e.2)
    (hv : StarAt e.2 v) (hu : StarAt e.2 u) : Same P Q v ↔ Same P Q u := by
  rw [← Quad.identify] at he
  obtain ⟨⟨r,t,w⟩,h,a⟩ := List.mem_map.mp he
  change r = e at a
  subst r
  have ok := List.all_eq_true.mp Quad.passed _ h
  have z := Quad.verified (root := t) p q w
  exact (any_order ok z hv).trans (any_order ok z hu).symm

theorem nonzero (p : Drawing P e.2) (hv : StarAt e.2 v) (h : key t = key v) :
    det P t ≠ 0 := by
  have r := (same_key (P := P) (Q := P) h).mpr (mul_self_pos.mpr (p.star_ne hv))
  exact mul_self_pos.mp r

private theorem equiv_swap {a b c d : Prop} (h : (a ↔ b) ↔ (c ↔ d)) :
    (a ↔ c) ↔ (b ↔ d) := by tauto

theorem signs (he : e ∈ Rim.pending) (p : Drawing P e.2) (q : Drawing Q e.2)
    (hv : StarAt e.2 v) (hu : StarAt e.2 u) (h : key t = key v) :
    0 ≤ P.height t.2 t.1 * P.height u.2 u.1 ↔ 0 ≤ Q.height t.2 t.1 * Q.height u.2 u.1 := by
  have ht := nonzero p hv h
  have jt := nonzero q hv h
  have a := p.star_ne hu
  have b := q.star_ne hu
  have k := (same_key (P := P) (Q := Q) h).trans (linked he p q hv hu)
  unfold Same at k
  rw [height_det,height_det,height_det,height_det,
    mul_mul_mul_comm,mul_mul_mul_comm (-4:ℝ) (det Q t) (-4:ℝ),
    mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < -4 * -4),
    mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < -4 * -4),
    le_iff_lt_or_eq,le_iff_lt_or_eq,or_iff_left (mul_ne_zero ht a).symm,or_iff_left (mul_ne_zero jt b).symm,
    Quad.compare ht a,Quad.compare jt b]
  rw [Quad.compare ht jt,Quad.compare a b] at k
  exact equiv_swap k

theorem extend (he : e ∈ Rim.pending) (p : Drawing P e.2) (q : Drawing Q e.2)
    (hv : StarAt e.2 v) (hu : StarAt e.2 u) (h : key t = key v)
    (ins : Inside L u) (seen' : seen L t.2) (distinct : sep t.2)
    (mat : Match P Q t.2 t.1) (g : Agree P Q L) : Agree P Q (t.1 :: L) := by
  have base := g.cross ins ins
  have sq : (P.height t.2 t.1 * P.height u.2 u.1)^2 =
      (Q.height t.2 t.1 * Q.height u.2 u.1)^2 := by
    rw [mul_pow,mul_pow,P.sq_height,Q.sq_height,g.project seen' mat mat,
      pow_two,base,pow_two]
  have same : P.height t.2 t.1 * P.height u.2 u.1 =
      Q.height t.2 t.1 * Q.height u.2 u.1 := by
    have z := signs he p q hv hu h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with r|r
    · exact r
    by_cases f : 0 ≤ P.height t.2 t.1 * P.height u.2 u.1
    · linarith only [r,f,z.mp f]
    · linarith only [r,f,mt z.mpr f]
  have add (y : Site) (hy : y ∈ L) : P.d t.1 y = Q.d t.1 y := by
    have j : Inside L (y,t.2) := ⟨hy,seen'⟩
    have prod := congrArg₂ (· * ·) same (g.cross j ins)
    rw [mul_mul_mul_comm,mul_mul_mul_comm (Q.height t.2 t.1) (Q.height u.2 u.1),← base] at prod
    have nz := hu.nz p.read p.screen
    have eq : P.height t.2 t.1 * P.height t.2 y = Q.height t.2 t.1 * Q.height t.2 y :=
      mul_right_cancel₀ (mul_ne_zero nz nz) prod
    rw [P.height_product,Q.height_product,g.project seen' mat (g.matches seen' hy),g.factor seen'] at eq
    exact mul_left_cancel₀ (Q.factor_pos distinct).ne' (by linarith only [eq])
  intro i hi j hj
  rcases List.mem_cons.mp hi with rfl|a
  · rcases List.mem_cons.mp hj with rfl|b
    · rw [P.self,Q.self]
    · exact add _ b
  rcases List.mem_cons.mp hj with rfl|b
  · rw [P.symm,Q.symm]; exact add _ a
  exact g _ a _ b

end
end Eight.Pivot
