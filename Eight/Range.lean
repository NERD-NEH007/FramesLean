import Eight.Reconstruction

/-! Nonnegative integer endpoint intervals for scaled real readings. -/
namespace Eight.Checker

structure Band where
  lo : Nat
  hi : Nat

def Band.Has (a : Band) (x : ℝ) := (a.lo : ℝ) ≤ x ∧ x ≤ a.hi
def Band.mul (a b : Band) : Band := ⟨a.lo*b.lo,a.hi*b.hi⟩
def Band.mid (a : Band) := a.lo+a.hi
def Band.rad (a : Band) := a.hi-a.lo

theorem Band.Has.nn {a : Band} {x : ℝ} (h : a.Has x) : 0 ≤ x :=
  le_trans (Nat.cast_nonneg _) h.1

theorem Band.Has.mul {a b : Band} {x y : ℝ} (p : a.Has x) (q : b.Has y) :
    (a.mul b).Has (x*y) := by
  simp only [Band.Has,Band.mul,Nat.cast_mul]
  exact ⟨mul_le_mul p.1 q.1 (Nat.cast_nonneg _) p.nn,
    mul_le_mul p.2 q.2 q.nn (Nat.cast_nonneg _)⟩

theorem Band.Has.center {a : Band} {x : ℝ} (h : a.Has x) :
    |2*x-a.mid| ≤ (a.rad:ℝ) := by
  have e : a.lo ≤ a.hi := by exact_mod_cast (h.1.trans h.2)
  rw [Band.rad,Band.mid,Nat.cast_sub e,Nat.cast_add,abs_le]
  constructor <;> linarith only [h.1,h.2]

structure Triple (α : Type) where
  x : α
  y : α
  z : α

abbrev Cell := Triple Band
abbrev Point := Triple ℝ

def Cell.Has (a : Cell) (u : Point) := a.x.Has u.x ∧ a.y.Has u.y ∧ a.z.Has u.z

def bil (u v : Point) : ℝ :=
  (u.x+u.y+u.z)*(v.x+v.y+v.z) - 2*(u.x*v.x+u.y*v.y+u.z*v.z)

def pos (a b : Cell) :=
  a.x.mid*(b.y.mid+b.z.mid)+a.y.mid*(b.x.mid+b.z.mid)+a.z.mid*(b.x.mid+b.y.mid)

def neg (a b : Cell) :=
  a.x.mid*b.x.mid+a.y.mid*b.y.mid+a.z.mid*b.z.mid

def diff (x y : Nat) := (x-y)+(y-x)

def lin (a b : Cell) :=
  diff (a.y.mid+a.z.mid) a.x.mid * b.x.rad +
  diff (a.x.mid+a.z.mid) a.y.mid * b.y.rad +
  diff (a.x.mid+a.y.mid) a.z.mid * b.z.rad

def width (a : Cell) := a.x.rad+a.y.rad+a.z.rad
def err (a b : Cell) := lin a b + lin b a + width a * width b

theorem cast_diff (x y : Nat) : (diff x y : ℝ) = |(x:ℝ)-y| := by
  rcases le_total x y with h|h
  · have g : (x:ℝ) ≤ y := by exact_mod_cast h
    rw [diff,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr g)]
    ring
  have g : (y:ℝ) ≤ x := by exact_mod_cast h
  rw [diff,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr g)]

noncomputable def center (a : Cell) : Point := ⟨a.x.mid,a.y.mid,a.z.mid⟩
noncomputable def shift (a : Cell) (u : Point) : Point :=
  ⟨2*u.x-a.x.mid,2*u.y-a.y.mid,2*u.z-a.z.mid⟩

theorem three_abs {a b c x y z : ℝ} (ha : |a| ≤ x) (hb : |b| ≤ y) (hc : |c| ≤ z) :
    |a+b+c| ≤ x+y+z :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)

theorem bil_abs (u v : Point) :
    |bil u v| ≤ (|u.x|+|u.y|+|u.z|)*(|v.x|+|v.y|+|v.z|) := by
  have e : bil u v = u.x*(-v.x+v.y+v.z)+u.y*(v.x+ -v.y+v.z)+u.z*(v.x+v.y+ -v.z) := by
    unfold bil
    ring
  rw [e,add_mul,add_mul]
  apply three_abs <;> rw [abs_mul] <;>
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _) <;>
    apply three_abs <;> simp

theorem linear_abs (a : Cell) {b : Cell} {v : Point} (q : b.Has v) :
    |bil (center a) (shift b v)| ≤ (lin a b : ℝ) := by
  have e (u w : Point) : bil u w =
      (u.y+u.z-u.x)*w.x + (u.x+u.z-u.y)*w.y + (u.x+u.y-u.z)*w.z := by
    unfold bil
    ring
  rw [e]
  simp only [center,shift,lin,Nat.cast_add,Nat.cast_mul,cast_diff]
  apply three_abs <;> rw [abs_mul] <;> apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  · exact q.1.center
  · exact q.2.1.center
  · exact q.2.2.center

theorem centered {a b : Cell} {u v : Point} (p : a.Has u) (q : b.Has v) :
    |4*bil u v - ((pos a b:ℝ) - neg a b)| ≤ (err a b:ℝ) := by
  have e : 4*bil u v - ((pos a b:ℝ) - neg a b) =
      bil (center a) (shift b v) + bil (center b) (shift a u) + bil (shift a u) (shift b v) := by
    simp only [pos,neg,Nat.cast_add,Nat.cast_mul,center,shift,bil]
    ring
  have w {a : Cell} {u : Point} (h : a.Has u) :
      |(shift a u).x| + |(shift a u).y| + |(shift a u).z| ≤ (width a:ℝ) := by
    simp only [width,Nat.cast_add]
    exact add_le_add (add_le_add h.1.center h.2.1.center) h.2.2.center
  rw [e,err,Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  exact three_abs (linear_abs a q) (linear_abs b p)
    ((bil_abs _ _).trans (mul_le_mul (w p) (w q) (by positivity) (by positivity)))

end Eight.Checker
