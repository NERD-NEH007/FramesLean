import Eight.Cut

/-! Scalar versions of the multiplier equations and cancellation across a cut. -/
namespace Eight.Stationary
noncomputable section
open Finset

variable (X : Stationary)

def delta (i : Site) := (2*X.S - ∑ j, X.a i j * X.r j) / X.r i

/-- A scalar evaluation of the equilibrium equations, with total value s. -/
def FieldEq (f : Site → ℝ) (s : ℝ) : Prop :=
  ∀ i, X.delta i * f i + (∑ j, X.a i j * f j) = s

theorem column_field (k : Site) : X.FieldEq (fun i => X.d i k) (X.r k) := by
  intro i
  have hp : 0 < X.r i := by linarith only [X.row_min i]
  have eq : ∑ j, X.a i j * (X.r i * X.d j k) = X.r i * ∑ j, X.a i j * X.d j k := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have q := X.equilibrium i k
  simp only [mul_sub,sum_sub_distrib,eq,← mul_assoc (X.a i _) (X.r _ ) (X.d i k),← sum_mul] at q
  apply mul_left_cancel₀ hp.ne'
  dsimp only [delta]
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hp.ne']
  linarith only [q]

variable {X} {f g : Site → ℝ} {s t : ℝ}

theorem FieldEq.add (hf : X.FieldEq f s) (hg : X.FieldEq g t) :
    X.FieldEq (fun x => f x + g x) (s+t) := by
  intro i
  simp only [mul_add,sum_add_distrib]
  linarith only [hf i,hg i]

theorem FieldEq.sub (hf : X.FieldEq f s) (hg : X.FieldEq g t) :
    X.FieldEq (fun x => f x - g x) (s-t) := by
  intro i
  simp only [mul_sub,sum_sub_distrib]
  linarith only [hf i,hg i]

theorem FieldEq.scale (hf : X.FieldEq f s) (c : ℝ) :
    X.FieldEq (fun x => c * f x) (c*s) := by
  intro i
  simp only [mul_left_comm _ c, ← mul_sum, ← mul_add,hf i]

theorem FieldEq.flux (hf : X.FieldEq f s) (hg : X.FieldEq g t) (i : Site) :
    ∑ j, X.a i j * (f i * g j - g i * f j) = f i * t - g i * s := by
  simp only [mul_sub, sum_sub_distrib, mul_left_comm (X.a i _) (f i),
    mul_left_comm (X.a i _) (g i), ← mul_sum]
  rw [← hf i, ← hg i]
  ring

/-- The interior terms of an antisymmetric sum vanish. -/
theorem cut_nonpos (X : Stationary) (U : Finset Site) (f g : Site → ℝ)
    (cross : ∀ i ∈ U, ∀ j ∉ U, 0 < X.a i j → f i * g j - g i * f j ≤ 0) :
    (∑ i ∈ U, ∑ j, X.a i j * (f i * g j - g i * f j)) ≤ 0 := by
  let b := fun i j => X.a i j * (f i * g j - g i * f j)
  have h (i) (hi : i ∈ U) : ∑ j, b i j ≤ ∑ j ∈ U, b i j := by
    rw [← sum_add_sum_compl U (b i)]
    apply add_le_of_nonpos_right
    apply sum_nonpos
    intro j hj
    rcases (X.nn i j).eq_or_lt with z|p
    · simp [b,← z]
    exact mul_nonpos_of_nonneg_of_nonpos p.le (cross i hi j (mem_compl.mp hj) p)
  have z : (∑ i ∈ U, ∑ j ∈ U, b i j) = -(∑ i ∈ U, ∑ j ∈ U, b i j) := by
    conv_rhs => rw [sum_comm,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    simp only [b,X.symm j i]
    ring
  exact (sum_le_sum h).trans (by linarith only [z])

theorem FieldEq.no_positive (hf : X.FieldEq f 0) (hg : X.FieldEq g t) (ht : 0 < t)
    (cross : ∀ i j, 0 < f i → f j ≤ 0 → 0 < X.a i j → f i * g j - g i * f j ≤ 0)
    (x : Site) : f x ≤ 0 := by
  by_contra! pos
  let U := univ.filter (fun i => 0 < f i)
  have hu (i) : i ∈ U ↔ 0 < f i := by simp [U]
  have bad := X.cut_nonpos U f g (by
    intro i hi j hj
    exact cross i j ((hu i).mp hi) (le_of_not_gt (fun h => hj ((hu j).mpr h))))
  simp only [hf.flux hg,mul_zero,sub_zero] at bad
  exact bad.not_gt (sum_pos (fun i hi => mul_pos ((hu i).mp hi) ht) ⟨x,(hu x).mpr pos⟩)

end
end Eight.Stationary
