import Eight.PolarExclusion

/-! Rational endpoints suffice for the two triangular components.
The cone C ≤ 2√A√B is closed under addition and positive scaling. -/
namespace Eight.Polar
noncomputable section

def Cone (a b c : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ b ∧ c ≤ 2 * Real.sqrt a * Real.sqrt b

theorem Cone.test {a b c : ℝ}
    (h : 0 ≤ a ∧ 0 ≤ b ∧ (c ≤ 0 ∨ c^2 ≤ 4*a*b)) : Cone a b c := by
  obtain ⟨ha,hb,t⟩ := h
  refine ⟨ha,hb,?_⟩
  have pos : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
  rcases t with t|t
  · exact t.trans pos
  have sq : (2 * Real.sqrt a * Real.sqrt b)^2 = 4*a*b := by
    rw [mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
    ring
  nlinarith only [t,sq,pos]

theorem Cone.scale {a b c k : ℝ} (h : Cone a b c) (hk : 0 ≤ k) :
    Cone (k*a) (k*b) (k*c) := by
  refine ⟨mul_nonneg hk h.1,mul_nonneg hk h.2.1,?_⟩
  rw [Real.sqrt_mul hk,Real.sqrt_mul hk]
  apply (mul_le_mul_of_nonneg_left h.2.2 hk).trans
  exact le_of_eq (by linear_combination -2 * Real.sqrt a * Real.sqrt b * Real.sq_sqrt hk)

theorem Cone.plus {a b c d e f : ℝ} (h : Cone a b c) (k : Cone d e f) :
    Cone (a+d) (b+e) (c+f) := by
  obtain ⟨ha,hb,hc⟩ := h
  obtain ⟨hd,he,hf⟩ := k
  apply Cone.test
  refine ⟨add_nonneg ha hd,add_nonneg hb he,?_⟩
  rcases le_total (c+f) 0 with l|l
  · exact Or.inl l
  right
  apply (pow_le_pow_left₀ l (add_le_add hc hf) 2).trans
  have q := sq_nonneg (Real.sqrt a * Real.sqrt e - Real.sqrt b * Real.sqrt d)
  have cs : (2 * Real.sqrt a * Real.sqrt b + 2 * Real.sqrt d * Real.sqrt e)^2 +
      4 * (Real.sqrt a * Real.sqrt e - Real.sqrt b * Real.sqrt d)^2 =
      4*((Real.sqrt a)^2+(Real.sqrt d)^2)*((Real.sqrt b)^2+(Real.sqrt e)^2) := by ring
  rw [Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hd,Real.sq_sqrt he] at cs
  linarith only [cs,q]

theorem interpolate {l x u : ℝ} (lo : l ≤ x) (hi : x ≤ u) (ne : l < u) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s=1 ∧ x=r*l+s*u := by
  have p := sub_pos.mpr ne
  refine ⟨(u-x)/(u-l),(x-l)/(u-l),div_nonneg (by linarith) p.le,
    div_nonneg (by linarith) p.le,?_,?_⟩ <;> field_simp <;> ring

/-- p² is replaced by its secant 5p−4 on [1,4]. -/
def Envelope (p x y z w : ℝ) :=
  Cone (x*y-3*p) (z*w-3*p) (x*w+y*z+p*(x+y+z+w-29)-4)

theorem envelope_mix {l m u : ℝ} (lo : l ≤ m) (hi : m ≤ u) (ne : l < u)
    {a b c d e f : ℝ} (hl : Cone (l*a+b) (l*c+d) (l*e+f))
    (hu : Cone (u*a+b) (u*c+d) (u*e+f)) : Cone (m*a+b) (m*c+d) (m*e+f) := by
  obtain ⟨r,s,hr,hs,t,h⟩ := interpolate lo hi ne
  convert (hl.scale hr).plus (hu.scale hs) using 1
  · linear_combination a*h - b*t
  · linear_combination c*h - d*t
  · linear_combination e*h - f*t

end
end Eight.Polar
