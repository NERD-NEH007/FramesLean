import Eight.SeparatePath

/-! Exposed triangles put the two pole loads in the rectangles used by the cone proof. -/
namespace Eight.Stationary
noncomputable section
open Finset Polar
variable {X : Stationary} {a b : Site} {U V : Finset Site}

private theorem triangle_load {x y z : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (p : x = 1) (q : y = 1 ∨ z = 1) (t : ℝ)
    (sq : t*t = (x+y+z)*(x+y+z) - 2*(x*x+y*y+z*z) - 2*0) :
    3 ≤ x+y+z ∧ x+y+z ≤ 6 ∧ (6-(x+y+z))*(x+y+z-2) ≤ t^2 := by
  rcases q with rfl | rfl <;> subst x <;>
    constructor
  · linarith
  · constructor
    · nlinarith only [sq,sq_nonneg t,sq_nonneg (z-4)]
    · linarith only [sq]
  · linarith
  · constructor
    · nlinarith only [sq,sq_nonneg t,sq_nonneg (y-4)]
    · linarith only [sq]

private theorem side_pair {x y r t : ℝ}
    (hx : 3 ≤ x) (hy : 3 ≤ y) (ha : (6-x)*(x-2) ≤ r^2) (hb : (6-y)*(y-2) ≤ t^2)
    (hc : r*t ≤ (x-2)*(y-2)) (hp : 0 < r*t) : 8 ≤ x+y := by
  by_contra! hn
  have he := mul_le_mul ha hb (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have hf := pow_le_pow_left₀ hp.le hc 2
  rw [mul_pow] at hf
  have q : 0 < (x-2)*(y-2) := mul_pos (by linarith) (by linarith)
  linarith only [he,hf,mul_pos q (show 0 < 8-x-y by linarith)]

theorem Island.triangle (h : X.Island a b U) (hc : U.card = 3) (g : X.CompleteSide U) :
    BoxPair (X.loads a U) (X.loads b U) ∧ (∑ k ∈ U, ∑ i ∈ U, X.d i k) = 6 := by
  obtain ⟨x,y,z,e,xy,xz,yz,ax,bx,_,_⟩ := h.facing hc
  have hx : x ∈ U := by simp [e]
  have hy : y ∈ U := by simp [e]
  have hz : z ∈ U := by simp [e]
  have ij := g x hx y hy xy
  have ik := g x hx z hz xz
  have jk := g y hy z hz yz
  have sum3 (f : Site → ℝ) : (∑ i ∈ U, f i) = f x + f y + f z := by
    rw [e,sum_insert (by simp [xy,xz] : x ∉ ({y,z} : Finset Site)),sum_pair yz,add_assoc]
  constructor
  case right =>
    simp only [sum3,X.diag,X.ds y x,X.ds z x,X.ds z y,ij,ik,jk]
    norm_num
  have ay := (ne_of_mem_of_not_mem hy h.aout).symm
  have az := (ne_of_mem_of_not_mem hz h.aout).symm
  have by' := (ne_of_mem_of_not_mem hy h.bout).symm
  have bz := (ne_of_mem_of_not_mem hz h.bout).symm
  have fa := X.floor a x (X.distinct ax)
  have fb := X.floor b x (X.distinct bx)
  have la := triangle_load fa (X.floor _ _ ay) (X.floor _ _ az) ax (h.two hc hy hz yz)
    (X.ht x y z a) (by rw [mixed_triangle ij ik jk,X.diag])
  have lb := triangle_load fb (X.floor _ _ by') (X.floor _ _ bz) bx (h.rev.two hc hy hz yz)
    (X.ht x y z b) (by rw [mixed_triangle ij ik jk,X.diag])
  have pos := h.strong.bounds.same ij ik jk (X.distinct ax) ay az (X.distinct bx) by' bz
  unfold loads
  rw [sum3,sum3]
  refine ⟨la.1,la.2.1,lb.1,lb.2.1,side_pair la.1 lb.1 la.2.2 lb.2.2 ?_ pos⟩
  rw [mixed_triangle ij ik jk]
  linarith only [X.floor _ _ h.ab,mul_nonneg (sub_nonneg.mpr fa) (sub_nonneg.mpr fb),
    mul_nonneg (sub_nonneg.mpr (X.floor _ _ ay)) (sub_nonneg.mpr (X.floor _ _ by')),
    mul_nonneg (sub_nonneg.mpr (X.floor _ _ az)) (sub_nonneg.mpr (X.floor _ _ bz))]

theorem Separation.pole_cap (h : X.Separation a b U V) (ph : X.Phases) : X.d a b ≤ 4 := by
  obtain ⟨x,hx,ax,bx⟩ := h.left.common h.sizeL
  obtain ⟨y,hy,ay,by'⟩ := h.right.common h.sizeR
  obtain ⟨w,p⟩ := ph a b
  have xx := ray_unit p x
  have yy := ray_unit p y
  rw [ax,bx,one_mul] at xx
  rw [ay,by',one_mul] at yy
  have t := ray_strict p h.left.ab ax bx ay by' (h.away hx hy)
  have d : 0 ≤ ip (w x) (w x) + ip (w y) (w y) + 2 * ip (w x) (w y) := by
    convert positive (w x+w y) using 1
    simp only [ip,Complex.add_re,Complex.add_im]
    ring
  linarith only [xx,yy,t,d]

theorem Separation.impossible (h : X.Separation a b U V) (ph : X.Phases) : False := by
  obtain ⟨l,t⟩ := h.left.triangle h.sizeL (h.complete ph)
  obtain ⟨r,u⟩ := h.right.triangle h.sizeR (h.sides.complete ph)
  exact h.left.cut.two_triangles h.split h.left.ab (h.pole_cap ph) h.left.strong.clusters l r t u

end
end Eight.Stationary
