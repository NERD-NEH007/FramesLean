import FrameDeletion.Statement
import Mathlib.Data.Finset.Sort
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Proofs for `FrameDeletion.Statement`. Only the pinned definitions and the pinned `Fintype` instance are used; the names here differ
from the pinned ones, so no pinned placeholder can be picked up. -/
namespace FrameDeletionProof
open FrameDeletion (minorSq total least share delete)

variable {k n N : ℕ}

/-- A `k`-set of the columns of `F_i`, seen as a `k`-set of the columns of `F`. -/
def lift (i : Fin (n + 1)) (c : Fin k ↪o Fin n) : Fin k ↪o Fin (n + 1) := c.trans (Fin.succAboveOrderEmb i)

theorem lift_apply (i : Fin (n + 1)) (c : Fin k ↪o Fin n) (a : Fin k) : lift i c a = i.succAbove (c a) := rfl

theorem minorSq_delete (F : Matrix (Fin k) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) (c : Fin k ↪o Fin n) :
    minorSq (delete F i) c = minorSq F (lift i c) := rfl

theorem minors_delete {F : Matrix (Fin k) (Fin (n + 1)) ℝ} (hF : ∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0)
    (i : Fin (n + 1)) (c : Fin k ↪o Fin n) : ((delete F i).submatrix id c).det ≠ 0 := hF (lift i c)

theorem emb_nonempty (h : k ≤ N) : Nonempty (Fin k ↪o Fin N) := ⟨Fin.castLEOrderEmb h⟩

theorem emb_le (c : Fin k ↪o Fin N) : k ≤ N := by
  simpa using Fintype.card_le_of_embedding c.toEmbedding

theorem minorSq_nonneg (F : Matrix (Fin k) (Fin N) ℝ) (c : Fin k ↪o Fin N) : 0 ≤ minorSq F c := sq_nonneg _

theorem minorSq_pos {F : Matrix (Fin k) (Fin N) ℝ} {c : Fin k ↪o Fin N} (h : (F.submatrix id c).det ≠ 0) :
    0 < minorSq F c := (sq_nonneg _).lt_of_ne' (pow_ne_zero 2 h)

theorem least_le (F : Matrix (Fin k) (Fin N) ℝ) (c : Fin k ↪o Fin N) : least F ≤ minorSq F c :=
  ciInf_le (Set.finite_range fun c => minorSq F c).bddBelow c

theorem least_mono (hk : k ≤ n) (F : Matrix (Fin k) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) : least F ≤ least (delete F i) := by
  have := emb_nonempty hk
  exact le_ciInf fun c => least_le F (lift i c)

theorem least_pos (hk : k ≤ N) {F : Matrix (Fin k) (Fin N) ℝ} (hF : ∀ c : Fin k ↪o Fin N, (F.submatrix id c).det ≠ 0) :
    0 < least F := by
  have := emb_nonempty hk
  obtain ⟨c, hc⟩ := exists_eq_ciInf_of_finite (f := fun c => minorSq F c)
  have h := minorSq_pos (hF c)
  exact lt_of_lt_of_eq h hc

theorem total_pos (hk : k ≤ N) {F : Matrix (Fin k) (Fin N) ℝ} (hF : ∀ c : Fin k ↪o Fin N, (F.submatrix id c).det ≠ 0) :
    0 < total F := by
  have := emb_nonempty hk
  exact Finset.sum_pos (fun c _ => minorSq_pos (hF c)) Finset.univ_nonempty

theorem positive_share (hk : k ≤ N) {F : Matrix (Fin k) (Fin N) ℝ}
    (hF : ∀ c : Fin k ↪o Fin N, (F.submatrix id c).det ≠ 0) : 0 < share F := div_pos (least_pos hk hF) (total_pos hk hF)

/-- The `k`-sets that avoid `i` are the lifts of the `k`-sets of the deletion. -/
theorem exists_lift (i : Fin (n + 1)) (c : Fin k ↪o Fin (n + 1)) (h : ∀ a, c a ≠ i) : ∃ c', lift i c' = c := by
  choose g hg using fun a => Fin.exists_succAbove_eq (h a)
  have hm : StrictMono g := fun a b hab => by
    rw [← Fin.succAbove_lt_succAbove_iff (p := i), hg, hg]
    exact c.strictMono hab
  exact ⟨OrderEmbedding.ofStrictMono g hm, RelEmbedding.ext fun a => hg a⟩

theorem lift_injective (i : Fin (n + 1)) : Function.Injective (lift (k := k) i) := fun _ _ h =>
  RelEmbedding.ext fun a => Fin.succAbove_right_injective (p := i) (congrArg (fun d : Fin k ↪o Fin (n + 1) => d a) h)

theorem total_delete (F : Matrix (Fin k) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    total (delete F i) = ∑ c : Fin k ↪o Fin (n + 1), if ∀ a, c a ≠ i then minorSq F c else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun c _ => lift i c) (fun c _ => ?_) (fun _ _ _ _ h => lift_injective i h) (fun c hc => ?_)
    (fun c _ => rfl)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a => Fin.succAbove_ne i (c a)⟩
  · obtain ⟨c', h⟩ := exists_lift i c (Finset.mem_filter.1 hc).2
    exact ⟨c', Finset.mem_univ _, h⟩

/-- A `k`-set of `n + 1` columns avoids exactly `n + 1 - k` of them. -/
theorem card_avoid (c : Fin k ↪o Fin (n + 1)) :
    ((Finset.univ.filter fun i : Fin (n + 1) => ∀ a, c a ≠ i).card : ℝ) = (n : ℝ) + 1 - k := by
  have h : (Finset.univ.filter fun i : Fin (n + 1) => ∀ a, c a ≠ i) = (Finset.univ.map c.toEmbedding)ᶜ := by
    ext i; simp
  rw [h, Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Nat.cast_sub (emb_le c)]
  push_cast; ring

theorem double_count (F : Matrix (Fin k) (Fin (n + 1)) ℝ) :
    ∑ i, total (delete F i) = ((n : ℝ) + 1 - k) * total F := by
  simp_rw [total_delete]
  rw [Finset.sum_comm, total, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_avoid]

theorem factor_pos (hk : k ≤ n) : 0 < (n : ℝ) + 1 - k := by
  have : (k : ℝ) ≤ n := Nat.cast_le.2 hk
  linarith

theorem rule_of_le (hk : k ≤ n) {F : Matrix (Fin k) (Fin (n + 1)) ℝ}
    (hF : ∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0) (v : Fin (n + 1) → ℝ) (hle : ∀ i, share (delete F i) ≤ v i) :
    (∑ i, 1 / v i) / ((n : ℝ) + 1 - k) ≤ 1 / share F := by
  have hl := least_pos (hk.trans n.le_succ) hF
  have h : ∀ i, 1 / v i * least F ≤ total (delete F i) := fun i => by
    have ht := total_pos hk (minors_delete hF i)
    have hv := (positive_share hk (minors_delete hF i)).trans_le (hle i)
    have h1 : least (delete F i) ≤ v i * total (delete F i) := (div_le_iff₀ ht).1 (hle i)
    rw [one_div_mul_eq_div, div_le_iff₀ hv, mul_comm]
    exact (least_mono hk F i).trans h1
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  rw [← Finset.sum_mul, double_count] at hs
  rw [share, one_div_div, div_le_div_iff₀ (factor_pos hk) hl]
  linarith

theorem equal_bounds (hk : k ≤ n) {F : Matrix (Fin k) (Fin (n + 1)) ℝ}
    (hF : ∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0) (v : ℝ) (hle : ∀ i, share (delete F i) ≤ v) :
    share F ≤ ((n : ℝ) + 1 - k) / ((n : ℝ) + 1) * v := by
  have hv := (positive_share hk (minors_delete hF 0)).trans_le (hle 0)
  have hs := positive_share (hk.trans n.le_succ) hF
  have hf := factor_pos hk
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have h := rule_of_le hk hF (fun _ => v) hle
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ, mul_one_div, div_div,
    div_le_div_iff₀ (mul_pos hv hf) hs] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hn]
  linarith

theorem exists_ge (hk : k ≤ n) {F : Matrix (Fin k) (Fin (n + 1)) ℝ}
    (hF : ∀ c : Fin k ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0) :
    ∃ i, ((n : ℝ) + 1) / ((n : ℝ) + 1 - k) * share F ≤ share (delete F i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => share (delete F i)) Finset.univ_nonempty
  have h := equal_bounds hk hF _ fun j => hi j (Finset.mem_univ j)
  have hn : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨i, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hn] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ (factor_pos hk)]
  linarith

theorem rule_three (hn : 3 ≤ n) {F : Matrix (Fin 3) (Fin (n + 1)) ℝ}
    (hF : ∀ c : Fin 3 ↪o Fin (n + 1), (F.submatrix id c).det ≠ 0) :
    (∑ i, 1 / share (delete F i)) / ((n : ℝ) - 2) ≤ 1 / share F := by
  have h := rule_of_le hn hF _ fun _ => le_rfl
  rwa [show (n : ℝ) + 1 - ((3 : ℕ) : ℝ) = n - 2 by push_cast; ring] at h

end FrameDeletionProof
