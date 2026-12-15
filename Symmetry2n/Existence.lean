/-
Non-vacuity: a maximizer exists for every `n ≥ 2` (paper §2, "by compactness").
The Parseval set is closed and lies in the compact box `|F r i| ≤ 1`, the function
`minMinorSq` is a finite infimum of continuous functions, and `[I₂ | 0]` is Parseval.
-/
module

public import Symmetry2n.Statement
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace Symmetry2n

open Matrix

/-- The Parseval set `{F | F Fᴴ = I}`. -/
def parsevalSet (n : ℕ) : Set (Matrix (Fin 2) (Fin n) ℂ) := {F | IsParseval F}

lemma isClosed_parsevalSet (n : ℕ) : IsClosed (parsevalSet n) :=
  isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose) continuous_const

lemma normSq_entry_le_one {n : ℕ} {F : Matrix (Fin 2) (Fin n) ℂ} (hF : IsParseval F)
    (r : Fin 2) (i : Fin n) : Complex.normSq (F r i) ≤ 1 := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M r r).re) hF
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.one_re, Complex.re_sum] at h
  have hterm : ∀ j : Fin n, (F r j * star (F r j)).re = Complex.normSq (F r j) := by
    intro j
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  simp only [hterm] at h
  rw [← h]
  exact Finset.single_le_sum (f := fun j => Complex.normSq (F r j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

lemma isCompact_parsevalSet (n : ℕ) : IsCompact (parsevalSet n) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 2 =>
      Set.pi Set.univ fun _ : Fin n => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hbox.of_isClosed_subset (isClosed_parsevalSet n) ?_
  intro F hF r _ i _
  have h1 := normSq_entry_le_one (show IsParseval F from hF) r i
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (F r i)]

lemma continuous_minMinorSq {n : ℕ} (hn : 2 ≤ n) :
    Continuous (fun F : Matrix (Fin 2) (Fin n) ℂ => minMinorSq F) := by
  haveI : Nonempty {p : Fin n × Fin n // p.1 < p.2} :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩⟩
  have hEq : (fun F : Matrix (Fin 2) (Fin n) ℂ => minMinorSq F) =
      fun F => Finset.univ.inf' Finset.univ_nonempty
        (fun p : {p : Fin n × Fin n // p.1 < p.2} => Complex.normSq (minor2 F p.1.1 p.1.2)) := by
    funext F
    rw [Finset.inf'_univ_eq_ciInf]
    rfl
  rw [hEq]
  refine Continuous.finset_inf'_apply _ fun p _ => ?_
  unfold minor2
  fun_prop

/-- The frame `[I₂ | 0]`. -/
def stdFrame (n : ℕ) (hn : 2 ≤ n) : Matrix (Fin 2) (Fin n) ℂ :=
  fun r i => if i = ⟨r.val, by omega⟩ then 1 else 0

lemma stdFrame_parseval (n : ℕ) (hn : 2 ≤ n) : IsParseval (stdFrame n hn) := by
  unfold IsParseval
  ext r s
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, stdFrame]
  have hterm : ∀ j : Fin n,
      ((if j = (⟨r.val, by omega⟩ : Fin n) then (1 : ℂ) else 0) *
        star (if j = (⟨s.val, by omega⟩ : Fin n) then (1 : ℂ) else 0)) =
      if j = (⟨r.val, by omega⟩ : Fin n) then
        (if (⟨r.val, by omega⟩ : Fin n) = ⟨s.val, by omega⟩ then 1 else 0) else 0 := by
    intro j
    by_cases h1 : j = (⟨r.val, by omega⟩ : Fin n) <;>
      by_cases h2 : j = (⟨s.val, by omega⟩ : Fin n) <;> simp_all
  simp only [hterm]
  rw [Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, if_true, Matrix.one_apply, Fin.ext_iff]

theorem maximizerExists : MaximizerExists := by
  intro n hn
  obtain ⟨F, hF, hmax⟩ := (isCompact_parsevalSet n).exists_isMaxOn
    ⟨stdFrame n hn, stdFrame_parseval n hn⟩ (continuous_minMinorSq hn).continuousOn
  exact ⟨F, hF, fun F' hF' => hmax hF'⟩

end Symmetry2n
