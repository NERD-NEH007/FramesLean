import Eight.PolarCut

/-! A three-site component with two common neighbors of the poles
has a forbidden direction for the other component. -/
namespace Eight.Stationary
noncomputable section
open Finset Polar

variable (X : Stationary)

def Phases : Prop :=
  ∀ a b : Site, ∃ w : Site → ℂ, ∀ i k, 2 * ip (w i) (w k) = X.ray a b i k

theorem phases_of (f : Family) (eq : ∀ i j, X.d i j * opt = readSq (f i) (f j)) :
    X.Phases := by
  intro a b
  refine ⟨poles f a b,fun i k => ?_⟩
  have h := phase_all f X eq a b i k
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im] at h
  unfold ip ray
  rw [X.ds i a,X.ds i b]
  linarith only [h]

structure TripleCut (a b x y z s u v : Site) : Prop where
  ab : a ≠ b
  xy : x ≠ y
  bz : b ≠ z
  au : a ≠ u
  bu : b ≠ u
  av : a ≠ v
  bv : b ≠ v
  sv : s ≠ v
  ax : X.d a x = 1
  bx : X.d b x = 1
  ay : X.d a y = 1
  by' : X.d b y = 1
  az : X.d a z = 1
  zx : X.d z x = 1
  zy : X.d z y = 1
  as' : X.d a s = 1
  bs : X.d b s = 1
  su : X.d s u = 1
  other : X.d s v = 1 ∨ (X.d a v = 1 ∧ X.d b v = 1)
  xs : 1 < X.d x s
  ys : 1 < X.d y s
  zs : 1 < X.d z s
  xv : 1 < X.d x v
  yv : 1 < X.d y v
  cut : X.Barrier {x,y,z} a b
  tail : ∀ g : Site → ℝ, (∑ k ∈ ({x,y,z} : Finset Site)ᶜ, g k) =
    g a + g b + g s + g u + g v

variable {X} {a b x y z s u v : Site}

theorem ray_unit {w : Site → ℂ} (h : ∀ i k, 2 * ip (w i) (w k) = X.ray a b i k)
    (i : Site) : ip (w i) (w i) = X.d a i * X.d b i := by
  have e := h i i
  unfold ray at e
  rw [X.ds i b,X.ds i a,X.diag] at e
  linarith only [e]

theorem ray_at {w : Site → ℂ} (h : ∀ i k, 2 * ip (w i) (w k) = X.ray a b i k)
    {i : Site} (ai : X.d a i = 1) (bi : X.d b i = 1) (k : Site) :
    2 * ip (w i) (w k) = X.d a k + X.d b k - X.d a b * X.d i k := by
  rw [h,ray,X.ds i a,X.ds i b,ai,bi,one_mul,one_mul]

theorem ray_strict {w : Site → ℂ} (h : ∀ i k, 2 * ip (w i) (w k) = X.ray a b i k)
    {i k : Site} (ab : a ≠ b) (ai : X.d a i = 1) (bi : X.d b i = 1)
    (ak : X.d a k = 1) (bk : X.d b k = 1) (ik : 1 < X.d i k) :
    2 * ip (w i) (w k) < 2-X.d a b := by
  rw [ray_at h ai bi,ak,bk]
  linarith only [mul_lt_mul_of_pos_left ik (X.pos_d ab)]

theorem triple_mass (X : Stationary) {w : Site → ℂ}
    (h : ∀ i k, 2 * ip (w i) (w k) = X.ray a b i k)
    (U : Finset Site) (s : Site) (neg : (∑ i ∈ U, X.ray a b s i) < 0) :
    0 < ∑ k ∈ U, ∑ i ∈ U, X.ray a b i k := by
  let A := ∑ i ∈ U, (w i).re
  let B := ∑ i ∈ U, (w i).im
  have e : 0 < 2*(A*A+B*B) := by
    by_contra! bad
    have ha : A = 0 := by nlinarith only [bad,sq_nonneg B]
    have hb : B = 0 := by nlinarith only [bad,sq_nonneg A]
    simp only [← h,ip,← mul_sum,sum_add_distrib] at neg
    change 2*((w s).re*A+(w s).im*B) < 0 at neg
    simp [ha,hb] at neg
  simp only [← h,ip,← mul_sum,← sum_mul,sum_add_distrib]
  exact e

end
end Eight.Stationary
