import Eight.Link
import Eight.Volume

/-!
A purely algebraic sign test for the five-column relation. The sixth point
is at cyclic offset six. No row ceiling or seven-column result is needed.
-/
namespace Eight
noncomputable section

def orient (a c d w : ℝ) := (1+a)*(w+c) + (1-a)*d
def across (a b u : ℝ) := 2 + (1+a)*(1+b) - 2*u

structure Section (a b c d u w : ℝ) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  hu : 1 ≤ u
  hw : 1 ≤ w
  heights : ∃ x y z : ℝ, x^2 = (3-a)*(1+a) ∧ y^2 = (3-b)*(1+b) ∧
    x*y = across a b u ∧ x*z = orient a c d w ∧ y*z = orient b d c w

variable {a b c d u w : ℝ}

theorem Section.range (s : Section a b c d u w) : a ≤ 3 ∧ b ≤ 3 := by
  obtain ⟨x,y,_,hx,hy,_⟩ := s.heights
  constructor
  · by_contra! h
    nlinarith only [hx,sq_nonneg x,mul_neg_of_neg_of_pos (sub_neg.mpr h)
      (show 0 < 1+a by linarith [s.ha])]
  · by_contra! h
    nlinarith only [hy,sq_nonneg y,mul_neg_of_neg_of_pos (sub_neg.mpr h)
      (show 0 < 1+b by linarith [s.hb])]

theorem Section.link (s : Section a b c d u w) (hu : u ≤ 4)
    (hh : 0 ≤ across a b u) : Link a b u := by
  refine ⟨s.ha,s.range.1,s.hb,s.range.2,s.hu,hu,?_⟩
  obtain ⟨x,y,_,hx,hy,hxy,_⟩ := s.heights
  have e : (height a * height b)^2 = (across a b u)^2 := by
    rw [mul_pow, height_sq s.ha s.range.1, height_sq s.hb s.range.2,
      ← hxy, mul_pow, hx, hy]
  have k : height a * height b = across a b u := by
    nlinarith only [e,hh,mul_nonneg (height_nn a) (height_nn b)]
  rw [bend,k,across]
  ring

private theorem pos_small (ha : 0 ≤ a) (ha' : a < 2) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hd' : d ≤ 3) (hw : 1 ≤ w) : 0 < orient a c d w := by
  unfold orient
  have h := mul_le_mul_of_nonneg_left (show 1 ≤ w+c by linarith) (show 0 ≤ 1+a by linarith)
  rcases le_total a 1 with k|k
  · linarith only [h,ha,mul_nonneg (sub_nonneg.mpr k) hd]
  · linarith only [h,ha',mul_le_mul_of_nonneg_left hd' (sub_nonneg.mpr k)]

private theorem Section.pos (s : Section a b c d u w)
    (p : 0 < orient a c d w) (q : 0 < orient b d c w) : 0 ≤ across a b u := by
  obtain ⟨x,y,z,_,_,hxy,hxz,hyz⟩ := s.heights
  by_contra! h
  have k : (x*y)*z^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  rw [show x*y*z^2 = (x*z)*(y*z) by ring,hxz,hyz] at k
  exact (mul_pos p q).not_ge k

theorem Section.sum (s : Section a b c d u w) (hu : u ≤ 4)
    (hc : 0 ≤ c) (hc' : c ≤ 3) (hd : 0 ≤ d) (hd' : d ≤ 3) : 2 ≤ a+b := by
  by_contra! h
  have g := s.pos (pos_small s.ha (by linarith [s.hb]) hc hd hd' s.hw)
    (pos_small s.hb (by linarith [s.ha]) hd hc hc' s.hw)
  have e := (s.link hu g).sum
  unfold mid at e
  linarith

theorem Section.lower (s : Section a b c d u w) : 1 ≤ a → b ≤ u := by
  intro h
  obtain ⟨x,y,_,hx,hy,hxy,_⟩ := s.heights
  unfold across at hxy
  linarith only [hx,hy,hxy,sq_nonneg (x-y),sq_nonneg (a-1),sq_nonneg (b-1),
    mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1+b by linarith [s.hb])]

theorem Section.flip (s : Section a b c d u w) : Section b a d c u w := by
  obtain ⟨x,y,z,hx,hy,hxy,hxz,hyz⟩ := s.heights
  refine ⟨s.hb,s.ha,s.hu,s.hw,y,x,z,hy,hx,?_,hyz,hxz⟩
  rw [mul_comm,hxy]
  unfold across
  ring

private theorem big_side (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hd' : d ≤ 3) (hw : 1 ≤ w) (hu : u ≤ 4) (h : across a b u < 0)
    (hbd : b < 1 → d ≤ w) : 0 < orient a c d w := by
  by_cases he : a < 2
  · exact pos_small ha he hc hd hd' hw
  have h1 : b < 1 := by
    by_contra! k
    unfold across at h
    linarith only [h,hu,mul_le_mul (not_lt.mp he) k (by norm_num) ha,not_lt.mp he,k]
  unfold orient
  have h2 := hbd h1
  linarith only [hw,hd,h2,hc,mul_nonneg ha (show 0 ≤ w+c-d by linarith)]

theorem Section.resolve (s : Section a b c d u w) (hu : u ≤ 4)
    (hc : 0 ≤ c) (hc' : c ≤ 3) (hd : 0 ≤ d) (hd' : d ≤ 3)
    (hbd : b < 1 → d ≤ w) (hac : a < 1 → c ≤ w) : Link a b u := by
  apply s.link hu
  by_contra! h
  have h' : across b a u < 0 := by unfold across at h ⊢; linarith
  exact h.not_ge (s.pos (big_side s.ha s.hb hc hd hd' s.hw hu h hbd)
    (big_side s.hb s.ha hd hc hc' s.hw hu h' hac))

end
end Eight
