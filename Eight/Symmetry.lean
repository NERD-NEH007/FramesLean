import Eight.Link

/-! Four reversals of strict order force equality across a half-turn. -/
namespace Eight
noncomputable section

private theorem low_root {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3) :
    Real.sqrt 3 * (1-x) ≤ height x ∧ (0 < x → Real.sqrt 3 * (1-x) < height x) := by
  have hn := height_nn x
  have he : (Real.sqrt 3 * (1-x))^2 = 3 * (1-x)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hs := height_sq hx hx'
  by_cases h : 1 < x
  · have ht := mul_neg_of_pos_of_neg (by positivity : 0 < Real.sqrt 3) (sub_neg.mpr h)
    exact ⟨ht.le.trans hn, fun _ => ht.trans_le hn⟩
  · constructor
    · nlinarith [mul_nonneg hx (sub_nonneg.mpr (le_of_not_gt h))]
    · intro hpos
      nlinarith [mul_pos hpos (show 0 < 2-x by linarith)]

theorem bend_mono {x X y : ℝ} (hx : 0 ≤ x) (hx' : X ≤ 3) (h : x < X)
    (hy : 0 ≤ y) (hy' : y ≤ 3) : bend x y < bend X y := by
  have hx0 := hx.trans_lt h
  have hx3 := h.le.trans hx'
  have hl := (low_root hx hx3).1
  have hh := (low_root hx0.le hx').2 hx0
  have aux : Real.sqrt 3 * (height X - height x) < X - x := by
    by_cases he : height X + height x = 0
    · have e : height X = 0 := by linarith [height_nn X,height_nn x]
      rw [e, show height x = 0 by linarith, sub_self, mul_zero]
      linarith
    have hs : 0 < height X + height x := by
      exact lt_of_le_of_ne (add_nonneg (height_nn X) (height_nn x)) (Ne.symm he)
    apply (mul_lt_mul_iff_left₀ hs).mp
    have heq : (height X-height x)*(height X+height x) = (X-x)*(2-X-x) := by
      linarith only [height_sq hx0.le hx',height_sq hx hx3]
    rw [mul_assoc,heq]
    have hs' : Real.sqrt 3*(2-X-x) < height X + height x := by linarith only [hl,hh]
    linarith only [mul_lt_mul_of_pos_left hs' (sub_pos.mpr h)]
  have hyu : height y ≤ Real.sqrt 3*(1+y) := by
    have e : (Real.sqrt 3*(1+y))^2 = 3*(1+y)^2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    have hh' : 0 < Real.sqrt 3*(1+y) := by positivity
    nlinarith only [e,hh',height_sq hy hy',hy,sq_nonneg y]
  have hp : 0 < 1+y := by linarith
  unfold bend
  rcases le_total (height X) (height x) with h1 | h1
  · linarith only [mul_le_mul_of_nonneg_right h1 (height_nn y),
      mul_pos (sub_pos.mpr h) hp]
  · linarith only [mul_le_mul_of_nonneg_left hyu (sub_nonneg.mpr h1),
      mul_lt_mul_of_pos_right aux hp]

theorem Link.flip {x y b : ℝ} (h : Link x y b) : Link y x b :=
  ⟨h.y0,h.y3,h.x0,h.x3,h.b1,h.b4,by rw [h.eq]; unfold bend; ring⟩

theorem Link.reverse {a b c d u : ℝ} (h : Link a b u) (g : Link c d u) (hac : a < c) :
    d < b := by
  have e := bend_mono h.x0 g.x3 hac h.y0 h.y3
  have eq := h.eq.symm.trans g.eq
  by_contra! h'
  rcases h'.eq_or_lt with e' | e'
  · subst d; exact e.ne eq
  have ec := bend_mono h.y0 g.y3 e' g.x0 g.x3
  unfold bend at eq e ec
  linarith only [eq,e,ec]

theorem half_turn {a b c d e f g h u v w z : ℝ}
    (ha : Link a b u) (hb : Link b c v) (hc : Link c d w) (hd : Link d e z)
    (he : Link e f u) (hf : Link f g v) (hg : Link g h w) (hh : Link h a z) :
    a = e ∧ b = f ∧ c = g ∧ d = h := by
  have heq : a = e := by
    rcases lt_trichotomy a e with k | k | k
    · exact (k.not_ge (hh.reverse hd (hc.reverse hg (hf.reverse hb (ha.reverse he k)))).le).elim
    · exact k
    · exact (k.not_ge (hd.reverse hh (hg.reverse hc (hb.reverse hf (he.reverse ha k)))).le).elim
  have same {i j k b : ℝ} (x : Link i j b) (y : Link i k b) : j = k := by
    rcases lt_trichotomy j k with l | l | l
    · exact (lt_irrefl _ (x.flip.reverse y.flip l)).elim
    · exact l
    · exact (lt_irrefl _ (y.flip.reverse x.flip l)).elim
  subst e
  have hbf := same ha he
  subst f
  have hcg := same hb hf
  subst g
  exact ⟨rfl,rfl,rfl,same hc hg⟩

end
end Eight
