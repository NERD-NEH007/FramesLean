import Eight.PolarPlane

/-! Rotation balance across a two-site separator, as a scalar identity from
the first variation. The second variation provides the direction of alignment. -/
namespace Eight.Stationary
noncomputable section
open Finset

variable (X : Stationary)
def Moment (f : Site → ℝ) : Prop := X.FieldEq f (∑ k, f k)
def ray (a b i k : Site) :=
  X.d i b * X.d a k + X.d i a * X.d b k - X.d a b * X.d i k
def Barrier (U : Finset Site) (a b : Site) : Prop :=
  ∀ i ∈ U, ∀ k ∈ Uᶜ, X.d i k = 1 → k = a ∨ k = b

theorem ray_zero (a b i : Site) : X.ray a b i a = 0 ∧ X.ray a b i b = 0 := by
  unfold ray
  rw [X.diag,X.diag,X.ds b a]
  constructor <;> ring

theorem ray_comm (a b i k : Site) : X.ray a b i k = X.ray a b k i := by
  unfold ray
  rw [X.ds i b,X.ds i a,X.ds k a,X.ds k b,X.ds i k]
  ring

theorem ray_moment (a b i : Site) : X.Moment (X.ray a b i) := by
  have e (j : Site) : X.Moment (X.d j) := by
    unfold Moment
    rw [X.rows]
    have h : X.d j = fun k => X.d k j := funext (X.ds j)
    rw [h]
    exact X.column_field j
  unfold Moment ray
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  exact (((e a).scale (X.d i b)).add ((e b).scale (X.d i a))).sub ((e i).scale (X.d a b))

variable {X} {U : Finset Site} {a b : Site}

theorem Barrier.balance (cut : X.Barrier U a b) {f g : Site → ℝ}
    (hf : X.Moment f) (hg : X.Moment g)
    (fa : f a = 0) (fb : f b = 0) (ga : g a = 0) (gb : g b = 0) :
    (∑ i ∈ U, f i) * (∑ k ∈ Uᶜ, g k) ≤ (∑ i ∈ U, g i) * (∑ k ∈ Uᶜ, f k) := by
  have h := X.cut_nonpos U f g (by
    intro i hi j hj w
    rcases cut i hi j (mem_compl.mpr hj) (X.contact i j w.ne') with rfl|rfl
    · simp [fa,ga]
    · simp [fb,gb])
  unfold Moment at hf hg
  simp only [hf.flux hg,sum_sub_distrib,← sum_mul] at h
  rw [← sum_add_sum_compl U f,← sum_add_sum_compl U g] at h
  linarith only [h]

theorem Barrier.incompatible (cut : X.Barrier U a b) (ab : a ≠ b) (test : X.ClusterTest)
    (s : Site) (left : (∑ i ∈ U, X.ray a b s i) < 0)
    (right : 0 < ∑ i ∈ Uᶜ, X.ray a b s i)
    (mass : 0 < ∑ k ∈ U, ∑ i ∈ U, X.ray a b i k) : False := by
  let f := fun k => ∑ i ∈ U, X.ray a b i k
  have hf : X.Moment f := by
    intro j
    dsimp only [f]
    rw [mul_sum]
    simp only [mul_sum]
    rw [sum_comm (s := univ) (t := U),← sum_add_distrib,sum_comm (s := univ) (t := U)]
    exact sum_congr rfl fun i _ => X.ray_moment a b i j
  have eq := cut.balance hf (X.ray_moment a b s)
    (sum_eq_zero fun i _ => (X.ray_zero _ _ _).1) (sum_eq_zero fun i _ => (X.ray_zero _ _ _).2)
    (X.ray_zero _ _ _).1 (X.ray_zero _ _ _).2
  exact (mul_pos mass right).not_ge (eq.trans
    (mul_nonpos_of_nonpos_of_nonneg left.le (test U a b ab cut)))

end
end Eight.Stationary
