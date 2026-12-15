import Eight.Isolation

/-! Three exposed edges at a center give a nonzero reconstruction height. -/
namespace Eight.Rebuild
noncomputable section
open Stationary

theorem star_det {a b c o : V} (R L M N : Rim.Form) (ro : 0 < R o)
    (lo' : L o = 0) (la : L a = 0) (lb : 0 < L b) (lc : 0 < L c)
    (mo : M o = 0) (ma : 0 < M a) (mb : M b = 0) (mc : 0 < M c)
    (no : N o = 0) (na : 0 < N a) (nb : 0 < N b) (nc : N c = 0) :
    heightAt a b c o ≠ 0 := by
  let v : Fin 4 → V := ![a,b,c,o]
  have ind : LinearIndependent ℝ v := by
    by_contra dep
    obtain ⟨g,h,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
    have rel (P : Rim.Form) :
        g 0 * P a + (g 1 * P b + (g 2 * P c + g 3 * P o)) = 0 := by
      simpa [v,Fin.sum_univ_succ] using congrArg P h
    have l := rel L
    have m := rel M
    have n := rel N
    simp only [lo',la,mo,mb,no,nc,mul_zero,zero_add,add_zero] at l m n
    have z : g 0 * (M a * L c * N b + N a * M c * L b) = 0 := by
      linear_combination L c * N b * m + M c * L b * n - M c * N b * l
    have g0 := (mul_eq_zero.mp z).resolve_right
      (add_pos (mul_pos (mul_pos ma lc) nb) (mul_pos (mul_pos na mc) lb)).ne'
    have g1 := (mul_eq_zero.mp (show g 1 * N b = 0 by simpa [g0] using n)).resolve_right nb.ne'
    have g2 := (mul_eq_zero.mp (show g 2 * M c = 0 by simpa [g0] using m)).resolve_right mc.ne'
    have g3 := (mul_eq_zero.mp (show g 3 * R o = 0 by simpa [g0,g1,g2] using rel R)).resolve_right ro.ne'
    exact hi (by fin_cases i <;> assumption)
  have unit : IsUnit (Matrix.of v) := Matrix.linearIndependent_rows_iff_isUnit.mp ind
  exact mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero

theorem Model.star {P : Model} (s : P.X.Screen) {A : Anchors} {x : Site}
    (distinct : sep A) (u : P.d x A.1 = 1) (v : P.d x A.2.1 = 1) (w : P.d x A.2.2 = 1) :
    P.height A x ≠ 0 := by
  obtain ⟨a,b,c⟩ := A
  obtain ⟨ab,ac,bc⟩ := distinct
  have ab' := P.order.injective.ne ab
  have ac' := P.order.injective.ne ac
  have bc' := P.order.injective.ne bc
  obtain ⟨L,l,h⟩ := s.edges (P.order x) (P.order a) u
  obtain ⟨M,m,j⟩ := s.edges (P.order x) (P.order b) v
  obtain ⟨N,n,k⟩ := s.edges (P.order x) (P.order c) w
  have ax : P.order a ≠ P.order x := (P.X.distinct u).symm
  have bx : P.order b ≠ P.order x := (P.X.distinct v).symm
  have cx : P.order c ≠ P.order x := (P.X.distinct w).symm
  have pos : 0 < P.X.traceForm (P.X.p (P.order x)) := by rw [P.X.trace_eval]; exact P.X.pos_r _
  exact star_det (a := P.X.p (P.order a)) (b := P.X.p (P.order b)) (c := P.X.p (P.order c))
    P.X.traceForm L M N pos (l _ (by simp)) (l _ (by simp)) (h _ (by simp [bx,ab'.symm]))
    (h _ (by simp [cx,ac'.symm])) (m _ (by simp)) (j _ (by simp [ax,ab'])) (m _ (by simp))
    (j _ (by simp [cx,bc'.symm])) (n _ (by simp)) (k _ (by simp [ax,ac']))
    (k _ (by simp [bx,bc'])) (n _ (by simp))

end
end Eight.Rebuild
