import Uniqueness.LinkFloor
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
namespace Uniqueness
open Matrix Frames36
def shape (x y z w : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let t := x+y+z+w
  !![0,t+2*x,t,t,t; t+2*x,0,t,t,t; t,t,0,t+2*y,t+2*z;
    t,t,t+2*y,0,t+2*w; t,t,t+2*z,t+2*w,0]

/-- On the two sign classes the only potential collisions are among the last three edges. -/
theorem no_collision (x y z w : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hw : 0≤w)
    (hd : (shape x y z w).det=0) : (y=0 ∨ z=0) ∧ (z=0 ∨ w=0) ∧ (w=0 ∨ y=0) := by
  let t := x+y+z+w
  have lb : 0 ≤ (shape x y z w).det - 24*(y^4*z + z^4*w + w^4*y) := by
    simp only [Matrix.det_succ_row_zero (n:=4),Matrix.det_succ_row_zero (n:=3),Fin.sum_univ_five,
      Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix_apply]
    change 0 ≤ ((-1)^0*0*((-1)^0*0*(0*0*0-0*(t+2*w)*(t+2*w)-(t+2*y)*(t+2*y)*0+(t+2*y)*(t+2*w)*(t+2*z)+(t+2*z)*(t+2*y)*(t+2*w)-(t+2*z)*0*(t+2*z))+(-1)^1*t*(t*0*0-t*(t+2*w)*(t+2*w)-(t+2*y)*t*0+(t+2*y)*(t+2*w)*t+(t+2*z)*t*(t+2*w)-(t+2*z)*0*t)+(-1)^2*t*(t*(t+2*y)*0-t*(t+2*w)*(t+2*z)-0*t*0+0*(t+2*w)*t+(t+2*z)*t*(t+2*z)-(t+2*z)*(t+2*y)*t)+(-1)^3*t*(t*(t+2*y)*(t+2*w)-t*0*(t+2*z)-0*t*(t+2*w)+0*0*t+(t+2*y)*t*(t+2*z)-(t+2*y)*(t+2*y)*t))+(-1)^1*(t+2*x)*((-1)^0*(t+2*x)*(0*0*0-0*(t+2*w)*(t+2*w)-(t+2*y)*(t+2*y)*0+(t+2*y)*(t+2*w)*(t+2*z)+(t+2*z)*(t+2*y)*(t+2*w)-(t+2*z)*0*(t+2*z))+(-1)^1*t*(t*0*0-t*(t+2*w)*(t+2*w)-(t+2*y)*t*0+(t+2*y)*(t+2*w)*t+(t+2*z)*t*(t+2*w)-(t+2*z)*0*t)+(-1)^2*t*(t*(t+2*y)*0-t*(t+2*w)*(t+2*z)-0*t*0+0*(t+2*w)*t+(t+2*z)*t*(t+2*z)-(t+2*z)*(t+2*y)*t)+(-1)^3*t*(t*(t+2*y)*(t+2*w)-t*0*(t+2*z)-0*t*(t+2*w)+0*0*t+(t+2*y)*t*(t+2*z)-(t+2*y)*(t+2*y)*t))+(-1)^2*t*((-1)^0*(t+2*x)*(t*0*0-t*(t+2*w)*(t+2*w)-(t+2*y)*t*0+(t+2*y)*(t+2*w)*t+(t+2*z)*t*(t+2*w)-(t+2*z)*0*t)+(-1)^1*0*(t*0*0-t*(t+2*w)*(t+2*w)-(t+2*y)*t*0+(t+2*y)*(t+2*w)*t+(t+2*z)*t*(t+2*w)-(t+2*z)*0*t)+(-1)^2*t*(t*t*0-t*(t+2*w)*t-t*t*0+t*(t+2*w)*t+(t+2*z)*t*t-(t+2*z)*t*t)+(-1)^3*t*(t*t*(t+2*w)-t*0*t-t*t*(t+2*w)+t*0*t+(t+2*y)*t*t-(t+2*y)*t*t))+(-1)^3*t*((-1)^0*(t+2*x)*(t*(t+2*y)*0-t*(t+2*w)*(t+2*z)-0*t*0+0*(t+2*w)*t+(t+2*z)*t*(t+2*z)-(t+2*z)*(t+2*y)*t)+(-1)^1*0*(t*(t+2*y)*0-t*(t+2*w)*(t+2*z)-0*t*0+0*(t+2*w)*t+(t+2*z)*t*(t+2*z)-(t+2*z)*(t+2*y)*t)+(-1)^2*t*(t*t*0-t*(t+2*w)*t-t*t*0+t*(t+2*w)*t+(t+2*z)*t*t-(t+2*z)*t*t)+(-1)^3*t*(t*t*(t+2*z)-t*(t+2*y)*t-t*t*(t+2*z)+t*(t+2*y)*t+0*t*t-0*t*t))+(-1)^4*t*((-1)^0*(t+2*x)*(t*(t+2*y)*(t+2*w)-t*0*(t+2*z)-0*t*(t+2*w)+0*0*t+(t+2*y)*t*(t+2*z)-(t+2*y)*(t+2*y)*t)+(-1)^1*0*(t*(t+2*y)*(t+2*w)-t*0*(t+2*z)-0*t*(t+2*w)+0*0*t+(t+2*y)*t*(t+2*z)-(t+2*y)*(t+2*y)*t)+(-1)^2*t*(t*t*(t+2*w)-t*0*t-t*t*(t+2*w)+t*0*t+(t+2*y)*t*t-(t+2*y)*t*t)+(-1)^3*t*(t*t*(t+2*z)-t*(t+2*y)*t-t*t*(t+2*z)+t*(t+2*y)*t+0*t*t-0*t*t)))-24*(y^4*z+z^4*w+w^4*y)
    dsimp only [t]
    ring_nf
    positivity
  rw [hd] at lb
  have h1 : y^4*z=0 := by nlinarith [show 0 ≤ y^4*z by positivity,show 0 ≤ z^4*w by positivity,show 0 ≤ w^4*y by positivity]
  have h2 : z^4*w=0 := by nlinarith [show 0 ≤ z^4*w by positivity,show 0 ≤ w^4*y by positivity]
  have h3 : w^4*y=0 := by nlinarith [show 0 ≤ w^4*y by positivity]
  simpa using And.intro (mul_eq_zero.mp h1) (And.intro (mul_eq_zero.mp h2) (mul_eq_zero.mp h3))

end Uniqueness
