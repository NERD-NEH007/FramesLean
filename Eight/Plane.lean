import Eight.PoleChart

/-! Strict lower supporting planes for the lifted points imply disjoint open segments.
At a vertex exposed by its radius, the outward ray misses the entire finite drawing. -/
namespace Eight
noncomputable section

def mix (t : ℝ) (x y : ℂ) := ((1-t:ℝ):ℂ)*x + (t:ℂ)*y

theorem mix_norm (t : ℝ) (x y c : ℂ) :
    ‖mix t x y - c‖^2 =
      (1-t)*‖x-c‖^2 + t*‖y-c‖^2 - t*(1-t)*‖x-y‖^2 := by
  simp only [mix,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

def OnEdge (z : Site → ℂ) (o x y : Site) (L : ℂ → ℝ) : Prop :=
  (∀ t u v, L (mix t u v) = (1-t)*L u + t*L v) ∧
  L (z x) = ‖z x‖^2 ∧ L (z y) = ‖z y‖^2 ∧
  (∀ k, o ≠ k → k ≠ x → k ≠ y → L (z k) < ‖z k‖^2)

namespace OnEdge
variable {z : Site → ℂ} {o x y : Site} {L : ℂ → ℝ}

theorem below (h : OnEdge z o x y L) {k : Site} (ok : o ≠ k) : L (z k) ≤ ‖z k‖^2 := by
  by_cases kx : k = x
  · subst k; exact h.2.1.le
  by_cases ky : k = y
  · subst k; exact h.2.2.1.le
  exact (h.2.2.2 k ok kx ky).le

theorem eval (h : OnEdge z o x y L) (t : ℝ) :
    L (mix t (z x) (z y)) = (1-t)*‖z x‖^2+t*‖z y‖^2 := by
  rw [h.1,h.2.1,h.2.2.1]

theorem clear (h : OnEdge z o x y L) (ne : z x ≠ z y) {k : Site} (ok : o ≠ k)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) : mix t (z x) (z y) ≠ z k := by
  intro eq
  have l := h.below ok
  rw [← eq,h.eval] at l
  have q := mix_norm t (z x) (z y) 0
  simp only [sub_zero] at q
  have p := mul_pos (mul_pos ht (sub_pos.mpr ht')) (sq_pos_of_pos (norm_sub_pos_iff.mpr ne))
  linarith only [l,q,p]

theorem disjoint (h : OnEdge z o x y L) {a b : Site} {M : ℂ → ℝ} (g : OnEdge z o a b M)
    (ox : o ≠ x) (oy : o ≠ y) (oa : o ≠ a) (ob : o ≠ b)
    (ax : a ≠ x) (ay : a ≠ y)
    {t u : ℝ} (ht : 0 < t) (ht' : t < 1) (hu : 0 < u) (hu' : u < 1) :
    mix t (z x) (z y) ≠ mix u (z a) (z b) := by
  intro eq
  have p : M (mix t (z x) (z y)) ≤ L (mix t (z x) (z y)) := by
    rw [g.1,h.eval]
    exact add_le_add (mul_le_mul_of_nonneg_left (g.below ox) (sub_pos.mpr ht').le)
      (mul_le_mul_of_nonneg_left (g.below oy) ht.le)
  rw [eq,g.eval,h.1] at p
  exact p.not_gt (add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left (h.2.2.2 _ oa ax ay) (sub_pos.mpr hu'))
    (mul_le_mul_of_nonneg_left (h.below ob) hu.le))

end OnEdge

theorem norm_dot (x y : ℂ) : 2*rp x y = ‖x‖^2+‖y‖^2-‖x-y‖^2 := by
  simp only [rp,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem rp_scale (x y : ℂ) (c : ℝ) : rp x ((c:ℂ)*y) = c * rp x y := by
  simp only [rp,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem rp_self (x : ℂ) : rp x x = ‖x‖^2 := by
  simp only [rp,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]

def Radial (z : Site → ℂ) (o x : Site) : Prop :=
  0 < ‖z x‖^2 ∧ ∀ k, o ≠ k → k ≠ x → rp (z x) (z k) < ‖z x‖^2

namespace Radial
variable {z : Site → ℂ} {o x : Site}

theorem bound (h : Radial z o x) {k : Site} (ok : o ≠ k) : rp (z x) (z k) ≤ ‖z x‖^2 := by
  by_cases e : k = x
  · subst k; exact (rp_self _).le
  exact (h.2 _ ok e).le

theorem clear (h : Radial z o x) {a b : Site} (oa : o ≠ a) (ob : o ≠ b)
    {c t : ℝ} (hc : 1 < c) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (c:ℂ)*z x ≠ mix t (z a) (z b) := by
  intro eq
  have add (w u v : ℂ) : rp w (u+v) = rp w u + rp w v := by
    simp only [rp,Complex.add_re,Complex.add_im]; ring
  have q := congrArg (rp (z x)) eq
  rw [mix,add,rp_scale,rp_scale,rp_scale,rp_self] at q
  linarith only [q,mul_pos (sub_pos.mpr hc) h.1,
    mul_le_mul_of_nonneg_left (h.bound oa) (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left (h.bound ob) ht]

theorem disjoint (h : Radial z o x) {y : Site} (g : Radial z o y)
    (ox : o ≠ x) (oy : o ≠ y) (xy : x ≠ y) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (c:ℂ)*z x ≠ (d:ℂ)*z y := by
  intro eq
  have q := congrArg (rp (z x)) eq
  have r := congrArg (rp (z y)) eq
  rw [rp_scale,rp_scale,rp_self] at q r
  rcases le_total c d with l | l
  · linarith only [r,mul_lt_mul_of_pos_left (g.2 x ox xy) hc,
      mul_le_mul_of_nonneg_right l g.1.le]
  · linarith only [q,mul_lt_mul_of_pos_left (h.2 y oy xy.symm) hd,
      mul_le_mul_of_nonneg_right l h.1.le]

end Radial
end
end Eight
