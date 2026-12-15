import Eight.ContactLimits

/-! A cycle of four triangular faces at a vertex exhausts its incident exposed edges.
The argument only needs linear dependence in dimension four. -/
namespace Eight.Rim
noncomputable section

abbrev Form := V →ₗ[ℝ] ℝ

/-- The middle ray in a two-edge path lies strictly across the diagonal
from any other exposed ray. All statements are homogeneous. -/
theorem across {o a b c x : V} (R L M N T : Form) (ro : 0 < R o)
    (lo' : L o = 0) (la : 0 < L a) (lb : L b = 0) (lc : L c = 0) (lx : 0 < L x)
    (mo : M o = 0) (ma : M a = 0) (mb : M b = 0) (mc : 0 < M c) (mx : 0 < M x)
    (no : N o = 0) (na : 0 < N a) (nb : 0 < N b) (nc : 0 < N c) (nx : N x = 0)
    (to' : T o = 0) (ta : T a = 0) (tb : 0 < T b) (tc : T c = 0) : T x < 0 := by
  let v : Fin 5 → V := ![o,a,b,c,x]
  have dep : ¬LinearIndependent ℝ v := by
    intro h
    have z := h.fintype_card_le_finrank
    simp [V] at z
  obtain ⟨g,h,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  have rel (P : Form) :
      g 0 * P o + (g 1 * P a + (g 2 * P b + (g 3 * P c + g 4 * P x))) = 0 := by
    have z := congrArg P h
    simpa [v,Fin.sum_univ_succ] using z
  have u := rel L
  have w := rel M
  have k := rel N
  have t := rel T
  simp only [lo',lb,lc,mo,ma,mb,no,nx,to',ta,tc,mul_zero,zero_add,add_zero] at u w k t
  have e : g 4 ≠ 0 := by
    intro f
    have i1 := (mul_eq_zero.mp (show g 1 * L a = 0 by simpa [f] using u)).resolve_right la.ne'
    have i3 := (mul_eq_zero.mp (show g 3 * M c = 0 by simpa [f] using w)).resolve_right mc.ne'
    have i2 := (mul_eq_zero.mp (show g 2 * N b = 0 by simpa [i1,i3] using k)).resolve_right nb.ne'
    have i0 := (mul_eq_zero.mp (show g 0 * R o = 0 by simpa [i1,i2,i3,f] using rel R)).resolve_right ro.ne'
    exact hi (by fin_cases i <;> assumption)
  have neg {p q r s : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
      (a' b' c' d' : ℝ) (hd : 0 < d') (l : a'*p+d'*q=0) (m : c'*r+d'*s=0)
      (n : a'*N a+(b'*N b+c'*N c)=0) (tt : b'*T b+d'*T x=0) : T x < 0 := by
    have aa : a' < 0 := neg_of_mul_neg_left (by linarith only [l,mul_pos hd hq] : a'*p < 0) hp.le
    have cc : c' < 0 := neg_of_mul_neg_left (by linarith only [m,mul_pos hd hs] : c'*r < 0) hr.le
    have bb : 0 < b' := pos_of_mul_pos_left (by
      linarith only [n,mul_neg_of_neg_of_pos aa na,mul_neg_of_neg_of_pos cc nc] : 0 < b'*N b) nb.le
    exact neg_of_mul_neg_right (by linarith only [tt,mul_pos bb tb] : d'*T x < 0) hd.le
  rcases e.lt_or_gt with f|f
  · apply neg la lx mc mx (-(g 1)) (-(g 2)) (-(g 3)) (-(g 4)) (neg_pos.mpr f) <;>
      linarith only [u,w,k,t]
  exact neg la lx mc mx (g 1) (g 2) (g 3) (g 4) f u w k t

end
end Eight.Rim
