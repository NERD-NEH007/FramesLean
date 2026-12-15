import Eight.PolarBox

namespace Eight.Polar
noncomputable section

theorem mix_p {p x y z w l u : ℝ} (lo : l ≤ p) (hi : p ≤ u) (ne : l < u)
    (hl : Envelope l x y z w) (hu : Envelope u x y z w) : Envelope p x y z w := by
  unfold Envelope at *
  convert envelope_mix lo hi ne (a := -3) (b := x*y) (c := -3) (d := z*w) (e := x+y+z+w-29) (f := x*w+y*z-4)
    (by convert hl using 1 <;> ring) (by convert hu using 1 <;> ring) using 1 <;> ring

theorem mix_x {p x y z w l u : ℝ} (lo : l ≤ x) (hi : x ≤ u) (ne : l < u)
    (hl : Envelope p l y z w) (hu : Envelope p u y z w) : Envelope p x y z w := by
  unfold Envelope at *
  convert envelope_mix lo hi ne (a := y) (b := -3*p) (c := 0) (d := z*w-3*p) (e := w+p) (f := y*z+p*(y+z+w-29)-4)
    (by convert hl using 1 <;> ring) (by convert hu using 1 <;> ring) using 1 <;> ring

theorem mix_y {p x y z w l u : ℝ} (lo : l ≤ y) (hi : y ≤ u) (ne : l < u)
    (hl : Envelope p x l z w) (hu : Envelope p x u z w) : Envelope p x y z w := by
  unfold Envelope at *
  convert envelope_mix lo hi ne (a := x) (b := -3*p) (c := 0) (d := z*w-3*p) (e := z+p) (f := x*w+p*(x+z+w-29)-4)
    (by convert hl using 1 <;> ring) (by convert hu using 1 <;> ring) using 1 <;> ring

theorem mix_z {p x y z w l u : ℝ} (lo : l ≤ z) (hi : z ≤ u) (ne : l < u)
    (hl : Envelope p x y l w) (hu : Envelope p x y u w) : Envelope p x y z w := by
  unfold Envelope at *
  convert envelope_mix lo hi ne (a := 0) (b := x*y-3*p) (c := w) (d := -3*p) (e := y+p) (f := x*w+p*(x+y+w-29)-4)
    (by convert hl using 1 <;> ring) (by convert hu using 1 <;> ring) using 1 <;> ring

theorem mix_w {p x y z w l u : ℝ} (lo : l ≤ w) (hi : w ≤ u) (ne : l < u)
    (hl : Envelope p x y z l) (hu : Envelope p x y z u) : Envelope p x y z w := by
  unfold Envelope at *
  convert envelope_mix lo hi ne (a := 0) (b := x*y-3*p) (c := z) (d := -3*p) (e := x+p) (f := y*z+p*(x+y+z-29)-4)
    (by convert hl using 1 <;> ring) (by convert hu using 1 <;> ring) using 1 <;> ring


def BoxPair (x y : ℝ) : Prop := 3 ≤ x ∧ x ≤ 6 ∧ 3 ≤ y ∧ y ≤ 6 ∧ 8 ≤ x+y

theorem BoxPair.rect {x y : ℝ} (h : BoxPair x y) :
    (3 ≤ x ∧ 4 ≤ y) ∨ (4 ≤ x ∧ 3 ≤ y) := by
  rcases le_total 4 y with a|a
  · exact Or.inl ⟨h.1,a⟩
  · exact Or.inr ⟨by linarith only [a,h.2.2.2.2],h.2.2.1⟩

set_option maxHeartbeats 4500000 in
theorem box_bound {p x y z w : ℝ} (p0 : 1 ≤ p) (p1 : p ≤ 4) (l : BoxPair x y)
    (r : BoxPair z w) : Envelope p x y z w := by
  rcases l.rect with ⟨xl,yl⟩|⟨xl,yl⟩
  all_goals rcases r.rect with ⟨zl,wl⟩|⟨zl,wl⟩
  all_goals apply mix_p p0 p1 (by norm_num)
  all_goals apply mix_x xl l.2.1 (by norm_num)
  all_goals apply mix_y yl l.2.2.2.1 (by norm_num)
  all_goals apply mix_z zl r.2.1 (by norm_num)
  all_goals apply mix_w wl r.2.2.2.1 (by norm_num)
  all_goals apply Cone.test
  all_goals norm_num

theorem cost_bound {p x y z w S q : ℝ} (p0 : 1 ≤ p) (p1 : p ≤ 4)
    (l : BoxPair x y) (r : BoxPair z w) (nn : 0 ≤ q)
    (sq : q^2 = 4*(x*y-3*p)*(z*w-3*p))
    (tot : p*S = (p+x+z)*(p+y+w) - ((x*y-3*p)+(z*w-3*p)+q)) : S ≤ 40 := by
  obtain ⟨a,b,t⟩ := box_bound p0 p1 l r
  have eq : q = 2*Real.sqrt (x*y-3*p)*Real.sqrt (z*w-3*p) := by
    refine (sq_eq_sq₀ nn (by positivity)).mp ?_
    rw [sq,mul_pow,mul_pow,Real.sq_sqrt a,Real.sq_sqrt b]
    ring
  rw [← eq] at t
  apply (mul_le_mul_iff_right₀ (by linarith : 0 < p)).mp
  linarith only [tot,t,mul_nonneg (sub_nonneg.mpr p0) (sub_nonneg.mpr p1)]

end
end Eight.Polar
