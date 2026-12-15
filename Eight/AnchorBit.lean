import Eight.ThreeAnchor

/-! One Boolean carries the simultaneous reflection choice for the entire new row.
The pivot is selected from the known readings, including when all known heights vanish. -/
namespace Eight.Rebuild
noncomputable section

def Agree (P Q : Model) (L : List Site) := ∀ i ∈ L, ∀ j ∈ L, P.d i j = Q.d i j
def Match (P Q : Model) (A : Anchors) (x : Site) :=
  P.d x A.1 = Q.d x A.1 ∧ P.d x A.2.1 = Q.d x A.2.1 ∧ P.d x A.2.2 = Q.d x A.2.2

def Model.pivot (P : Model) (L : List Site) (A : Anchors) : Site :=
  Classical.epsilon (fun i => i ∈ L ∧ P.form A i i ≠ 0)

def Model.flag (P : Model) (L : List Site) (t : Step) : Bool := by
  classical
  exact decide (0 ≤ P.height t.2 t.1 * P.height t.2 (P.pivot L t.2))

variable {P Q : Model} {L : List Site} {A : Anchors} {x y : Site}

theorem Agree.matches (e : Agree P Q L) (s : seen L A) (hx : x ∈ L) : Match P Q A x :=
  ⟨e _ hx _ s.1,e _ hx _ s.2.1,e _ hx _ s.2.2⟩

theorem Agree.project (e : Agree P Q L) (s : seen L A)
    (p : Match P Q A x) (q : Match P Q A y) : P.form A x y = Q.form A x y := by
  unfold Model.form
  rw [e _ s.1 _ s.2.1,e _ s.1 _ s.2.2,e _ s.2.1 _ s.2.2,
    p.1,p.2.1,p.2.2,q.1,q.2.1,q.2.2]

theorem Agree.factor (e : Agree P Q L) (s : seen L A) : P.factor A = Q.factor A := by
  unfold Model.factor
  rw [e _ s.1 _ s.2.1,e _ s.1 _ s.2.2,e _ s.2.1 _ s.2.2]

theorem Agree.pivot (e : Agree P Q L) (s : seen L A) : P.pivot L A = Q.pivot L A := by
  unfold Model.pivot
  congr 1
  funext i
  by_cases hi : i ∈ L
  · rw [e.project s (e.matches s hi) (e.matches s hi)]
  · simp [hi]

theorem Model.sq_height (P : Model) (A : Anchors) (x : Site) :
    P.height A x ^ 2 = P.form A x x := by rw [pow_two,P.height_product,P.self,mul_zero,sub_zero]

theorem Agree.products (e : Agree P Q L) (s : seen L A) (p : Match P Q A x)
    (same : P.flag L (x,A) = Q.flag L (x,A)) (hy : y ∈ L) :
    P.height A x * P.height A y = Q.height A x * Q.height A y := by
  by_cases ex : ∃ i, i ∈ L ∧ P.form A i i ≠ 0
  case neg =>
    have u : P.form A y y = 0 := Classical.byContradiction fun n => ex ⟨y,hy,n⟩
    have v := e.project s (e.matches s hy) (e.matches s hy)
    rw [show P.height A y = 0 from sq_eq_zero_iff.mp ((P.sq_height A y).trans u),
      show Q.height A y = 0 from sq_eq_zero_iff.mp
        ((Q.sq_height A y).trans (v.symm.trans u)),mul_zero,mul_zero]
  let j := P.pivot L A
  have t : j ∈ L ∧ P.form A j j ≠ 0 := Classical.epsilon_spec ex
  have sq : (P.height A x * P.height A j)^2 = (Q.height A x * Q.height A j)^2 := by
    rw [mul_pow,mul_pow,P.sq_height,P.sq_height,Q.sq_height,Q.sq_height,
      e.project s p p,e.project s (e.matches s t.1) (e.matches s t.1)]
  simp only [Model.flag,← e.pivot s,decide_eq_decide] at same
  have m : P.height A x * P.height A j = Q.height A x * Q.height A j := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with q|q
    · exact q
    change (0 ≤ P.height A x * P.height A j ↔ 0 ≤ Q.height A x * Q.height A j) at same
    by_cases u : 0 ≤ P.height A x * P.height A j
    · linarith only [q,u,same.mp u]
    · linarith only [q,u,mt same.mpr u]
  have n : P.height A y * P.height A j = Q.height A y * Q.height A j := by
    rw [P.height_product,Q.height_product,e.project s (e.matches s hy) (e.matches s t.1),
      e.factor s,e _ hy _ t.1]
  have b := congrArg₂ (· * ·) m n
  rw [mul_mul_mul_comm,mul_mul_mul_comm (Q.height A x),← pow_two,← pow_two,P.sq_height,Q.sq_height,
    ← e.project s (e.matches s t.1) (e.matches s t.1)] at b
  exact mul_right_cancel₀ t.2 b

theorem Agree.extend (e : Agree P Q L) (s : seen L A) (distinct : sep A) (p : Match P Q A x)
    (same : P.flag L (x,A) = Q.flag L (x,A)) : Agree P Q (x :: L) := by
  have add (i) (hi : i ∈ L) : P.d x i = Q.d x i := by
    have b := e.products s p same hi
    rw [P.height_product,Q.height_product,e.project s p (e.matches s hi),e.factor s] at b
    exact mul_left_cancel₀ (Q.factor_pos distinct).ne' (by linarith only [b])
  intro i hi j hj
  rcases List.mem_cons.mp hi with ix|hi'
  · subst i
    rcases List.mem_cons.mp hj with jx|hj'
    · subst j; rw [P.self,Q.self]
    · exact add _ hj'
  rcases List.mem_cons.mp hj with jx|hj'
  · subst j; rw [P.symm,Q.symm]; exact add _ hi'
  · exact e _ hi' _ hj'

end
end Eight.Rebuild
