import Eight.PolarBound

/-! The sums on opposite sides of a separator satisfy a rank-one identity. -/
namespace Eight.Stationary
noncomputable section
open Finset Polar
variable (X : Stationary)

def Across (a b : Site) (U V : Finset Site) := ∑ k ∈ V, ∑ i ∈ U, X.ray a b i k
def loads (a : Site) (U : Finset Site) := ∑ i ∈ U, X.d a i
def Split (a b : Site) (U V : Finset Site) : Prop :=
  ∀ f : Site → ℝ, (∑ k ∈ Uᶜ, f k) = f a + f b + ∑ k ∈ V, f k

theorem across_comm (a b : Site) (U V : Finset Site) :
    X.Across a b U V = X.Across a b V U := by
  unfold Across
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => X.ray_comm _ _ _ _

theorem across_value (a b : Site) (U : Finset Site) :
    X.Across a b U U = 2*X.loads a U * X.loads b U -
       X.d a b * ∑ k ∈ U, ∑ i ∈ U, X.d i k := by
  have hh (i k : Site) : X.ray a b i k =
      X.d b i*X.d a k + X.d a i*X.d b k - X.d a b*X.d i k := by
    rw [ray,X.ds i b,X.ds i a]
  simp only [Across,loads,hh,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum]
  ring

theorem combined (a b : Site) (U : Finset Site) :
    X.Moment (fun k => ∑ i ∈ U, X.ray a b i k) := by
  intro j
  dsimp only
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := U),← sum_add_distrib,sum_comm (s := univ) (t := U)]
  exact sum_congr rfl fun i _ => X.ray_moment a b i j

variable {X} {U V : Finset Site} {a b : Site}
theorem Split.remove (e : Split a b U V) (X : Stationary) (W : Finset Site) :
    X.Across a b W Uᶜ = X.Across a b W V := by
  unfold Across
  rw [e _,sum_eq_zero (s := W) (f := fun i => X.ray a b i a)
    (fun i _ => (X.ray_zero a b i).1),sum_eq_zero (s := W) (f := fun i => X.ray a b i b)
    (fun i _ => (X.ray_zero a b i).2),zero_add,zero_add]

theorem Barrier.rank (cut : X.Barrier U a b) (e : Split a b U V) :
    X.Across a b U V ^ 2 = X.Across a b U U * X.Across a b V V := by
  have le (W T : Finset Site) :
      X.Across a b W U * X.Across a b T V ≤ X.Across a b T U * X.Across a b W V := by
    rw [← e.remove X T,← e.remove X W]
    exact cut.balance (X.combined a b W) (X.combined a b T)
      (sum_eq_zero fun i _ => (X.ray_zero a b i).1) (sum_eq_zero fun i _ => (X.ray_zero a b i).2)
      (sum_eq_zero fun i _ => (X.ray_zero a b i).1) (sum_eq_zero fun i _ => (X.ray_zero a b i).2)
  have eq := le_antisymm (le V U) (le U V)
  rwa [X.across_comm a b V U,← pow_two] at eq

theorem Split.total_cost (e : Split a b U V) (X : Stationary) :
    X.d a b*X.S =
    (X.d a b + X.loads a U + X.loads a V)*(X.d a b + X.loads b U + X.loads b V) -
      (X.Across a b U U/2 + X.Across a b V V/2 + X.Across a b U V) := by
  have all (W : Finset Site) : X.Across a b W univ = X.Across a b W U + X.Across a b W V := by
    rw [← e.remove X W]
    exact (sum_add_sum_compl U _).symm
  have t := X.across_value a b univ
  have col (k : Site) : ∑ i, X.d i k = X.r k := by simp only [X.ds _ k,X.rows]
  have ra : X.loads a univ = X.d a b + X.loads a U + X.loads a V := by
    unfold loads
    rw [← sum_add_sum_compl U,e _,X.diag]
    ring
  have rb : X.loads b univ = X.d a b + X.loads b U + X.loads b V := by
    unfold loads
    rw [← sum_add_sum_compl U,e _,X.diag,X.ds b a]
    ring
  simp only [col,X.total,ra,rb] at t
  rw [all,X.across_comm a b univ U,X.across_comm a b univ V,all,all,
    X.across_comm a b V U] at t
  linarith only [t]

theorem Barrier.two_triangles (cut : X.Barrier U a b) (e : Split a b U V) (ab : a ≠ b)
    (p4 : X.d a b ≤ 4) (test : X.ClusterTest)
    (l : BoxPair (X.loads a U) (X.loads b U)) (r : BoxPair (X.loads a V) (X.loads b V))
    (lu : (∑ k ∈ U, ∑ i ∈ U, X.d i k) = 6) (rv : (∑ k ∈ V, ∑ i ∈ V, X.d i k) = 6) :
    False := by
  have nn : 0 ≤ X.Across a b U V := by rw [← e.remove X U]; exact test U a b ab cut
  have sq := cut.rank e
  have tot := e.total_cost X
  rw [X.across_value,X.across_value,lu,rv] at sq tot
  have ub := cost_bound (S := X.S) (X.floor a b ab) p4 l r nn
    (by linarith only [sq]) (by linarith only [tot])
  linarith only [ub,X.lower]

end
end Eight.Stationary
