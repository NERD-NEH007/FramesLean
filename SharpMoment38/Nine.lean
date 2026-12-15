module

public import SharpMoment38.SIC

/-!
# The corollary at `n = 9`: `∑ q_T² ≥ 1/72`

For a Parseval frame `x₁, …, x₉`, delete column `m`; the remaining eight columns have
frame operator `I - xₘxₘ*`.  Whitening them by `B = I + t xₘxₘ*` (with `det B = 1/√(1-wₘ)`,
`wₘ = ‖xₘ‖²`) gives a Parseval frame with eight columns, so the deleted moment is at least
`(1 - wₘ)²/8` (in terms of `D₄ = 6 ∑ q_T²`).  Each triple avoids six indices and
`∑ (1 - wₘ) = 6`, so Cauchy–Schwarz gives `6 D₄ ≥ 36/(9·8)`.
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset ComplexConjugate

/-! ### Deleting one index -/

lemma sum_succAbove_eq (m : Fin 9) (h : Fin 9 → ℝ) :
    ∑ j : Fin 8, h (m.succAbove j) = ∑ i, if i = m then 0 else h i := by
  rw [Fin.sum_univ_succAbove (fun i => if i = m then 0 else h i) m]
  simp [Fin.succAbove_ne]

lemma triple_delete (m : Fin 9) (g : Fin 9 → Fin 9 → Fin 9 → ℝ) :
    ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, g (m.succAbove i) (m.succAbove j) (m.succAbove k) =
      ∑ i, ∑ j, ∑ k, if i = m then 0 else if j = m then 0 else if k = m then 0 else g i j k := by
  rw [sum_succAbove_eq m (fun i => ∑ j : Fin 8, ∑ k : Fin 8, g i (m.succAbove j) (m.succAbove k))]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = m
  · simp [hi]
  · simp only [hi, if_false]
    rw [sum_succAbove_eq m (fun j => ∑ k : Fin 8, g i j (m.succAbove k))]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = m
    · simp [hj]
    · simp only [hj, if_false]
      rw [sum_succAbove_eq m (fun k => g i j k)]

theorem count_avoid : ∀ i j k : Fin 9, i ≠ j → j ≠ k → i ≠ k →
    (∑ m : Fin 9, if i = m then 0 else if j = m then 0 else if k = m then 0 else 1 : ℕ) = 6 := by
  decide

lemma sum_deletions (g : Fin 9 → Fin 9 → Fin 9 → ℝ) (h12 : ∀ i k, g i i k = 0)
    (h23 : ∀ i j, g i j j = 0) (h13 : ∀ i j, g i j i = 0) :
    ∑ m : Fin 9, ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
      g (m.succAbove i) (m.succAbove j) (m.succAbove k) = 6 * ∑ i, ∑ j, ∑ k, g i j k := by
  simp only [triple_delete]
  have swap : ∀ F : Fin 9 → Fin 9 → Fin 9 → Fin 9 → ℝ,
      ∑ m, ∑ i, ∑ j, ∑ k, F m i j k = ∑ i, ∑ j, ∑ k, ∑ m, F m i j k := by
    intro F
    have e1 : ∑ m, ∑ i, ∑ j, ∑ k, F m i j k =
        ∑ m : Fin 9, ∑ p : Fin 9 × Fin 9 × Fin 9, F m p.1 p.2.1 p.2.2 := by
      simp only [Fintype.sum_prod_type]
    have e2 : ∑ i, ∑ j, ∑ k, ∑ m, F m i j k =
        ∑ p : Fin 9 × Fin 9 × Fin 9, ∑ m : Fin 9, F m p.1 p.2.1 p.2.2 := by
      simp only [Fintype.sum_prod_type]
    rw [e1, e2, Finset.sum_comm]
  rw [swap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hij : i = j
  · subst hij; simp [h12]
  by_cases hjk : j = k
  · subst hjk; simp [h23]
  by_cases hik : i = k
  · subst hik; simp [h13]
  have hc := count_avoid i j k hij hjk hik
  have e : ∀ m, (if i = m then (0 : ℝ) else if j = m then 0 else if k = m then 0 else g i j k) =
      g i j k * ((if i = m then 0 else if j = m then 0 else if k = m then 0 else 1 : ℕ) : ℝ) := by
    intro m; split_ifs <;> simp
  simp only [e, ← Finset.mul_sum]
  rw [← Nat.cast_sum, hc]
  push_cast; ring

/-! ### Whitening one deletion -/

/-- `I + t x x*`. -/
noncomputable def rk1 (t : ℝ) (x : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun a r => (if a = r then 1 else 0) + (t : ℂ) * x a * conj (x r)

lemma det_rk1 (t : ℝ) (x : Fin 3 → ℂ) : (rk1 t x).det = 1 + (t : ℂ) * (nsq x : ℂ) := by
  rw [nsq_ofReal, Matrix.det_fin_three]
  simp [rk1, Fin.sum_univ_three]
  ring

/-- If `∑ yⱼ yⱼ* = I - x x*` with `‖x‖² = w < 1`, the eight vectors have `D₄ ≥ (1-w)²/8`. -/
lemma D4_deleted (y : Fin 8 → Fin 3 → ℂ) (x : Fin 3 → ℂ)
    (hG : ∀ r s, ∑ j, y j r * conj (y j s) = (if r = s then 1 else 0) - x r * conj (x s))
    (hw1 : nsq x < 1) : (1 - nsq x) ^ 2 / 8 ≤ D4 y := by
  set w := nsq x with hwdef
  have hw0 : 0 ≤ w := nsq_nonneg x
  have h1w : 0 < 1 - w := by linarith
  set s : ℝ := (Real.sqrt (1 - w))⁻¹ with hsdef
  have hs2 : s ^ 2 * (1 - w) = 1 := by
    rw [hsdef, inv_pow, Real.sq_sqrt h1w.le, inv_mul_cancel₀ h1w.ne']
  have hspos : 0 < s := by rw [hsdef]; positivity
  clear_value s
  -- choose `t` with `1 + t w = s`
  obtain ⟨t, ht⟩ : ∃ t : ℝ, 1 + t * w = s ∧ t ^ 2 * w * (1 - w) + 2 * t * (1 - w) - 1 = 0 := by
    by_cases hw : w = 0
    · refine ⟨1 / 2, ?_, ?_⟩
      · rw [hw] at hs2 ⊢
        nlinarith
      · rw [hw]; ring
    · refine ⟨(s - 1) / w, by field_simp; ring, ?_⟩
      field_simp
      linear_combination hs2
  obtain ⟨hts, hrel⟩ := ht
  set B := rk1 t x with hB
  -- the whitened vectors are tight
  have hwC : (w : ℂ) = ∑ r, x r * conj (x r) := nsq_ofReal x
  have hT : IsTight (fun j => B *ᵥ y j) := by
    intro a c
    have key : ∀ j, (B *ᵥ y j) a * star ((B *ᵥ y j) c) =
        ∑ r, ∑ s', (B a r * conj (B c s')) * (y j r * conj (y j s')) := by
      intro j
      simp only [Matrix.mulVec, dotProduct, RCLike.star_def, map_sum, map_mul,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s' _ => ?_
      ring
    rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_comm]
    have e2 : ∀ r, ∑ j, ∑ s', B a r * conj (B c s') * (y j r * conj (y j s')) =
        ∑ s', B a r * conj (B c s') * ((if r = s' then 1 else 0) - x r * conj (x s')) := by
      intro r
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [← Finset.mul_sum, hG]
    rw [Finset.sum_congr rfl fun r _ => e2 r]
    have hrelC : (t : ℂ) ^ 2 * (w : ℂ) * (1 - (w : ℂ)) + 2 * (t : ℂ) * (1 - (w : ℂ)) - 1 = 0 := by
      exact_mod_cast hrel
    rw [hwC] at hrelC
    have expand : ∑ r, ∑ s', B a r * conj (B c s') *
        ((if r = s' then 1 else 0) - x r * conj (x s')) =
        (if a = c then 1 else 0) + x a * conj (x c) *
          ((t : ℂ) ^ 2 * (∑ r, x r * conj (x r)) * (1 - ∑ r, x r * conj (x r)) +
            2 * (t : ℂ) * (1 - ∑ r, x r * conj (x r)) - 1) := by
      fin_cases a <;> fin_cases c <;>
        simp [hB, rk1, Fin.sum_univ_three, Complex.conj_ofReal] <;> ring
    rw [expand, hrelC, mul_zero, add_zero]
  -- apply the eight-column bound
  have h8 := D4_ge (Matrix.of fun r j => (B *ᵥ y j) r)
    ((isParseval_cols_iff _).2 (by exact hT))
  have hc : cols (Matrix.of fun r j => (B *ᵥ y j) r) = fun j => B *ᵥ y j := by
    funext j r; simp [cols]
  rw [hc, D4_mulVec, hB, det_rk1] at h8
  have hn : Complex.normSq (1 + (t : ℂ) * (w : ℂ)) = s ^ 2 := by
    rw [show (1 : ℂ) + t * w = ((1 + t * w : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal,
      hts]
    ring
  rw [← hwdef, hn] at h8
  have hD := D4_nonneg y
  have e : (1 - w) ^ 2 * ((s ^ 2) ^ 2 * D4 y) = D4 y := by
    have : (1 - w) ^ 2 * (s ^ 2) ^ 2 = 1 := by rw [← mul_pow, mul_comm, hs2]; norm_num
    rw [← mul_assoc, this, one_mul]
  have h1w2 : 0 ≤ (1 - w) ^ 2 := sq_nonneg _
  calc (1 - w) ^ 2 / 8 = (1 - w) ^ 2 * (1 / 8) := by ring
    _ ≤ (1 - w) ^ 2 * ((s ^ 2) ^ 2 * D4 y) := mul_le_mul_of_nonneg_left h8 h1w2
    _ = D4 y := e

/-! ### The bound at `n = 9` -/

lemma isTight_wtight {n : ℕ} {x : Fin n → Fin 3 → ℂ} (hx : IsTight x) :
    WTight (fun _ => (1 : ℝ)) x := by
  intro a c
  have h := hx a c
  simpa [RCLike.star_def] using h

theorem D4_nine (Φ : Matrix (Fin 3) (Fin 9) ℂ) (hΦ : IsParseval Φ) : 1 / 12 ≤ D4 (cols Φ) := by
  have hx := (isParseval_cols_iff Φ).1 hΦ
  set x := cols Φ with hxdef
  have hT1 := isTight_wtight hx
  -- `‖xₘ‖² ≤ 1`
  have hwle : ∀ m, nsq (x m) ≤ 1 := by
    intro m
    have h := sum_w_hh hT1 (x m)
    simp only [one_mul] at h
    have hle : hh (x m) (x m) ≤ ∑ j, hh (x m) (x j) :=
      Finset.single_le_sum (f := fun j => hh (x m) (x j)) (fun j _ => hh_nonneg _ _)
        (Finset.mem_univ m)
    rw [hh_self, h] at hle
    nlinarith [nsq_nonneg (x m)]
  -- `∑ ‖xₘ‖² = 3`
  have hsum : ∑ m, nsq (x m) = 3 := by
    apply Complex.ofReal_injective
    push_cast
    simp only [nsq_ofReal]
    rw [Finset.sum_comm]
    have : ∀ r, ∑ m, x m r * conj (x m r) = 1 := by
      intro r; have h := hx r r; simpa [RCLike.star_def] using h
    simp [this]
  -- each deletion
  have hdel : ∀ m : Fin 9, (1 - nsq (x m)) ^ 2 / 8 ≤
      D4 (fun j : Fin 8 => x (m.succAbove j)) := by
    intro m
    rcases lt_or_eq_of_le (hwle m) with hlt | heq
    · apply D4_deleted _ (x m) _ hlt
      intro r s
      have h := hx r s
      rw [Fin.sum_univ_succAbove _ m] at h
      simp only [RCLike.star_def] at h
      rw [← h]; ring
    · rw [heq]; simp only [sub_self]; norm_num; exact D4_nonneg _
  have hsumdel : ∑ m : Fin 9, D4 (fun j : Fin 8 => x (m.succAbove j)) = 6 * D4 x := by
    simp only [D4]
    exact sum_deletions (fun i j k => dd (x i) (x j) (x k) ^ 2)
      (fun i k => by simp [dd_self12]) (fun i j => by simp [dd_self23])
      (fun i j => by simp [dd_self13])
  have hcs : (∑ m : Fin 9, (1 - nsq (x m))) ^ 2 ≤ 9 * ∑ m : Fin 9, (1 - nsq (x m)) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 9)))
      (f := fun m => 1 - nsq (x m))
    simpa using this
  have h6 : ∑ m : Fin 9, (1 - nsq (x m)) = 6 := by
    rw [Finset.sum_sub_distrib, hsum]; simp; norm_num
  rw [h6] at hcs
  have hsd : ∑ m : Fin 9, (1 - nsq (x m)) ^ 2 / 8 ≤
      ∑ m : Fin 9, D4 (fun j : Fin 8 => x (m.succAbove j)) :=
    Finset.sum_le_sum fun m _ => hdel m
  rw [hsumdel, ← Finset.sum_div] at hsd
  linarith

/-- **Corollary (`n = 9`)**: every Parseval frame with 3 rows and 9 columns has
`∑ q_T² ≥ 1/72`. -/
theorem moment_nine_ge (Φ : Matrix (Fin 3) (Fin 9) ℂ) (hΦ : IsParseval Φ) :
    1 / 72 ≤ moment2 Φ := by
  have h6 := six_mul_moment2 Φ
  have h := D4_nine Φ hΦ
  linarith

end SharpMoment38
