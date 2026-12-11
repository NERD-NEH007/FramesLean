import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Local37
/-- The signed entry at position j in a little-endian row of biased 64-bit digits. -/
def unpack (row j : Nat) : Int := ((row >>> (64*j)) % (2^64) : Nat) - (2^63 : Int)

def dotRows (a b : Array Int) (rank : Nat) : Int :=
  ((List.range rank).map fun s => a[s]! * b[s]!).sum

/-- Check all ordered pairs and validate both array dimensions. -/
def gramOK (K : Array Nat) (F : Array (Array Int)) (rank : Nat) : Bool :=
  K.size == F.size && F.all (fun row => row.size == rank) &&
    (List.range K.size).all (fun i => (List.range K.size).all (fun j =>
      decide (dotRows F[i]! F[j]! rank < 4096 * unpack K[i]! j)))

theorem checked_entry {K : Array Nat} {F : Array (Array Int)} {rank : Nat}
    (h : gramOK K F rank = true) (i j : Fin K.size) :
    dotRows F[i.val]! F[j.val]! rank < 4096 * unpack K[i.val]! j.val := by
  simp only [gramOK, Bool.and_eq_true, List.all_eq_true] at h
  exact of_decide_eq_true (h.2 _ (List.mem_range.mpr i.isLt) _ (List.mem_range.mpr j.isLt))

/-- Strictly positive residuals plus a real Gram square give strict positivity on a simplex. -/
theorem gram_simplex {n k : ℕ} (K : Fin n → Fin n → ℝ) (F : Fin n → Fin k → ℝ)
    (h : ∀ i j, (∑ s, F i s * F j s) < K i j)
    (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    0 < ∑ i, ∑ j, p i * p j * K i j := by
  have hex : ∃ a, 0 < p a := by
    by_contra! hn
    have hz (i) : p i = 0 := le_antisymm (hn i) (hp i)
    simp [hz] at hs
  obtain ⟨a,ha⟩ := hex
  have pos : 0 < ∑ i, ∑ j, p i * p j * (K i j - ∑ s, F i s * F j s) := by
    apply Finset.sum_pos'
    · exact fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp i) (hp j)) (sub_nonneg.mpr (h i j).le)
    · refine ⟨a, Finset.mem_univ _, Finset.sum_pos' ?_ ?_⟩
      · exact fun j _ => mul_nonneg (mul_nonneg ha.le (hp j)) (sub_nonneg.mpr (h a j).le)
      · exact ⟨a, Finset.mem_univ _, mul_pos (mul_pos ha ha) (sub_pos.mpr (h a a))⟩
  have alg (i j) : p i * p j * (∑ s, F i s * F j s) =
      ∑ s, (p i * F i s) * (p j * F j s) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib, alg] at pos
  have sq : (∑ i, ∑ j, ∑ s, (p i * F i s) * (p j * F j s)) =
      ∑ s, (∑ i, p i * F i s)^2 := by
    calc
      _ = ∑ i, ∑ s, ∑ j, (p i * F i s) * (p j * F j s) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s, ∑ i, ∑ j, (p i * F i s) * (p j * F j s) := Finset.sum_comm
      _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, ← pow_two]
  rw [sq] at pos
  linarith [Finset.sum_nonneg (s := Finset.univ) (fun s _ => sq_nonneg (∑ i, p i * F i s))]
end Local37
