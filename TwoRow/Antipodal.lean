import TwoRow.Lift

/-! Centering by antipodal doubling. -/
namespace TwoRow
noncomputable section
open Matrix CeilingProof Finset

def neg (p : Point) : Point := ⟨-p.x, -p.y, -p.z, by simpa using p.unit⟩

theorem neg_left (p q : Point) : dot (neg p) q = -dot p q := by
  unfold dot neg
  dsimp
  ring

theorem neg_right (p q : Point) : dot p (neg q) = -dot p q := by
  unfold dot neg
  dsimp
  ring

variable {n : ℕ}

def double (p : Fin n → Point) : Fin (n+n) → Point :=
  Fin.addCases p (fun i => neg (p i))

theorem double_balance (p : Fin n → Point) {a : ℝ} (ha : (n : ℝ)*a = 1) :
    Balanced (double p) (fun _ => a) := by
  constructor
  · simp [nsmul_eq_mul, add_mul, ha]
    norm_num
  all_goals
    rw [Fin.sum_univ_add]
    simp only [double, Fin.addCases_left, Fin.addCases_right]
    simp [neg]

theorem double_sep (p : Fin n → Point) {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ i j, i ≠ j → dot (p i) (p j) = c ∨ dot (p i) (p j) = -c) :
    ∀ i j, i ≠ j → dot (double p i) (double p j) ≤ c := by
  have pos (i j : Fin n) (hij : i ≠ j) : dot (p i) (p j) ≤ c := by
    rcases hp i j hij with h | h <;> linarith
  have opp (i j : Fin n) : -dot (p i) (p j) ≤ c := by
    by_cases hij : i = j
    · rw [hij, dot_self]
      linarith
    · rcases hp i j hij with h | h <;> linarith
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    intro h <;> simp only [double, Fin.addCases_left, Fin.addCases_right, neg_left, neg_right, neg_neg]
  · exact pos _ _ (fun e => h (congrArg _ e))
  · exact opp _ _
  · exact opp _ _
  · exact pos _ _ (fun e => h (congrArg _ e))

theorem antipodal_frame (p : Fin n → Point) {c a m : ℝ} (hc : 0 ≤ c)
    (hp : ∀ i j, i ≠ j → dot (p i) (p j) = c ∨ dot (p i) (p j) = -c)
    (ha : 0 < a) (ht : (n : ℝ)*a = 1) (hm : 2*m = a*a*(1-c)) :
    ∃ F : Mat 2 (n+n), F * Fᴴ = 1 ∧ Floor F m ∧ ∀ i, energy F i = a := by
  apply of_points (double p) (fun _ => a) (fun _ => ha) (double_balance p ht)
  intro i j hij
  rw [hm]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (double_sep p hc hp i j hij) _) (by positivity)

end
end TwoRow
