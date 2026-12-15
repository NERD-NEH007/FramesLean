import Eight.Rim

/-! Four contacts in a cycle among the neighbors of a hub exclude a fifth neighbor. -/
namespace Eight.Rim
noncomputable section
open Finset

variable {X : Stationary} {o a b c d x : Site}

theorem opposite (s : X.Screen) (oa : X.d o a = 1) (ob : X.d o b = 1)
    (oc : X.d o c = 1) (ox : X.d o x = 1) (ab : X.d a b = 1) (bc : X.d b c = 1)
    (ac : a ≠ c) (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c)
    (T : Form) (tz : T (X.p o) = 0) (ta : T (X.p a) = 0)
    (tb : 0 < T (X.p b)) (tc : T (X.p c) = 0) : T (X.p x) < 0 := by
  obtain ⟨L,l,u⟩ := s.triangles o b c ob oc bc
  obtain ⟨M,m,v⟩ := s.triangles o a b oa ob ab
  obtain ⟨N,n,w⟩ := s.edges o x ox
  have pos : 0 < X.traceForm (X.p o) := by rw [X.trace_eval]; exact X.pos_r _
  refine across X.traceForm L M N T pos (l o (by simp)) (u a ?_) (l b (by simp))
    (l c (by simp)) (u x ?_) (m o (by simp)) (m a (by simp)) (m b (by simp)) (v c ?_)
    (v x ?_) (n o (by simp)) (w a ?_) (w b ?_) (w c ?_) (n x (by simp)) tz ta tb tc
  all_goals simp [ac,ac.symm,xa,xb,xc,xa.symm,xb.symm,xc.symm,(X.distinct oa).symm,
    (X.distinct ob).symm,(X.distinct oc).symm,(X.distinct ox).symm,X.distinct ab,(X.distinct bc).symm]

theorem wheel (s : X.Screen) (oa : X.d o a = 1) (ob : X.d o b = 1)
    (oc : X.d o c = 1) (od : X.d o d = 1) (ox : X.d o x = 1)
    (ab : X.d a b = 1) (bc : X.d b c = 1) (ad : X.d a d = 1) (dc : X.d d c = 1)
    (ac : a ≠ c) (db : d ≠ b) (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) (xd : x ≠ d) : False := by
  obtain ⟨L,l,u⟩ := s.triangles o b c ob oc bc
  obtain ⟨M,m,v⟩ := s.triangles o a b oa ob ab
  obtain ⟨N,n,w⟩ := s.edges o x ox
  have la := u a (by simp [(X.distinct oa).symm,X.distinct ab,ac])
  have mc := v c (by simp [(X.distinct oc).symm,ac.symm,(X.distinct bc).symm])
  have nb := w b (by simp [(X.distinct ob).symm,xb.symm])
  let T := N - (N (X.p a)/L (X.p a)) • L - (N (X.p c)/M (X.p c)) • M
  have tz : T (X.p o) = 0 := by simp [T,n o (by simp),l o (by simp),m o (by simp)]
  have ta : T (X.p a) = 0 := by simp [T,m a (by simp),div_mul_cancel₀ _ la.ne']
  have tb : 0 < T (X.p b) := by simpa [T,l b (by simp),m b (by simp)] using nb
  have tc : T (X.p c) = 0 := by simp [T,l c (by simp),div_mul_cancel₀ _ mc.ne']
  have td := opposite s oa ob oc od ab bc ac (X.distinct ad).symm db (X.distinct dc) T tz ta tb tc
  have tx := opposite s oa ob oc ox ab bc ac xa xb xc T tz ta tb tc
  have bad := opposite s oa od oc ox ad dc ac xa xd xc (-T)
    (by simp [tz]) (by simp [ta]) (by simpa using td) (by simp [tc])
  exact tx.not_ge (neg_neg_iff_pos.mp (show -(T (X.p x)) < 0 from bad)).le

end
end Eight.Rim
