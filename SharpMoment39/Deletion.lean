module

public import SharpMoment38.Headline
public import SharpMoment39.Statement

/-!
# Deleting one column from a Parseval frame with `N + 1` columns

General-`N` versions of the deletion argument of `SharpMoment38.Nine`:

* `sum_deletions_gen`: every triple of distinct indices avoids `N - 2` of the `N + 1`
  indices, so the deleted fourth moments sum to `(N - 2) · D₄`;
* `whiten_exists`: whitening a deletion by `B = I + t x x*` gives a Parseval frame,
  `D₄(deleted) = (1 - w)² · D₄(whitened)`, and `(2t + t² w)(1 - w) = 1`;
* `nsq_rk1`: `‖B y‖² = ‖y‖² + (2t + t² w) |⟨x, y⟩|²` (Sherman–Morrison for `B² = (I - x x*)⁻¹`);
* `deletion_ge`, `deletion_gt`, `deletion_eq`: the bound `c (N-2)/(N+1) ≤ D₄` from a bound `c`
  for `N` columns, its strict form, and what equality forces.
-/

@[expose] public section

namespace SharpMoment39

open Matrix Finset ComplexConjugate SharpMoment38

/-! ### Counting deletions -/

lemma sum_succAbove_eq' {N : ℕ} (m : Fin (N + 1)) (h : Fin (N + 1) → ℝ) :
    ∑ j : Fin N, h (m.succAbove j) = ∑ i, if i = m then 0 else h i := by
  rw [Fin.sum_univ_succAbove (fun i => if i = m then 0 else h i) m]
  simp [Fin.succAbove_ne]

lemma triple_delete' {N : ℕ} (m : Fin (N + 1)) (g : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, g (m.succAbove i) (m.succAbove j) (m.succAbove k) =
      ∑ i, ∑ j, ∑ k, if i = m then 0 else if j = m then 0 else if k = m then 0 else g i j k := by
  rw [sum_succAbove_eq' m (fun i => ∑ j : Fin N, ∑ k : Fin N, g i (m.succAbove j) (m.succAbove k))]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = m
  · simp [hi]
  · simp only [hi, if_false]
    rw [sum_succAbove_eq' m (fun j => ∑ k : Fin N, g i j (m.succAbove k))]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = m
    · simp [hj]
    · simp only [hj, if_false]
      rw [sum_succAbove_eq' m (fun k => g i j k)]

lemma count_avoid_gen {N : ℕ} (i j k : Fin (N + 1)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (∑ m : Fin (N + 1), if i = m then (0 : ℝ) else if j = m then 0 else if k = m then 0 else 1) =
      (N : ℝ) - 2 := by
  have e : ∀ m : Fin (N + 1), (if i = m then (0 : ℝ) else if j = m then 0 else if k = m then 0
      else 1) = 1 - ((if m = i then 1 else 0) + (if m = j then 1 else 0) + (if m = k then 1 else 0)) := by
    intro m
    by_cases hi : m = i
    · subst hi; simp [hij, hik]
    · by_cases hj : m = j
      · subst hj; simp [hi, hjk, Ne.symm hi]
      · by_cases hk : m = k
        · subst hk; simp [hi, hj, Ne.symm hi, Ne.symm hj]
        · simp [hi, hj, hk, Ne.symm hi, Ne.symm hj, Ne.symm hk]
  rw [Finset.sum_congr rfl fun m _ => e m, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  simp
  ring

lemma sum_deletions_gen {N : ℕ} (g : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → ℝ)
    (h12 : ∀ i k, g i i k = 0) (h23 : ∀ i j, g i j j = 0) (h13 : ∀ i j, g i j i = 0) :
    ∑ m : Fin (N + 1), ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      g (m.succAbove i) (m.succAbove j) (m.succAbove k) =
        ((N : ℝ) - 2) * ∑ i, ∑ j, ∑ k, g i j k := by
  simp only [triple_delete']
  have swap : ∀ F : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → ℝ,
      ∑ m, ∑ i, ∑ j, ∑ k, F m i j k = ∑ i, ∑ j, ∑ k, ∑ m, F m i j k := by
    intro F
    have e1 : ∑ m, ∑ i, ∑ j, ∑ k, F m i j k =
        ∑ m : Fin (N + 1), ∑ p : Fin (N + 1) × Fin (N + 1) × Fin (N + 1), F m p.1 p.2.1 p.2.2 := by
      simp only [Fintype.sum_prod_type]
    have e2 : ∑ i, ∑ j, ∑ k, ∑ m, F m i j k =
        ∑ p : Fin (N + 1) × Fin (N + 1) × Fin (N + 1), ∑ m : Fin (N + 1), F m p.1 p.2.1 p.2.2 := by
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
  have e : ∀ m, (if i = m then (0 : ℝ) else if j = m then 0 else if k = m then 0 else g i j k) =
      g i j k * (if i = m then (0 : ℝ) else if j = m then 0 else if k = m then 0 else 1) := by
    intro m; split_ifs <;> simp
  simp only [e, ← Finset.mul_sum, count_avoid_gen i j k hij hjk hik]
  ring

lemma D4_sum_deletions {N : ℕ} (x : Fin (N + 1) → Fin 3 → ℂ) :
    ∑ m : Fin (N + 1), D4 (fun j : Fin N => x (m.succAbove j)) = ((N : ℝ) - 2) * D4 x := by
  simp only [D4]
  exact sum_deletions_gen (fun i j k => dd (x i) (x j) (x k) ^ 2)
    (fun i k => by simp [dd_self12]) (fun i j => by simp [dd_self23])
    (fun i j => by simp [dd_self13])

/-! ### Whitening one deletion -/

lemma rk1_mulVec (t : ℝ) (x y : Fin 3 → ℂ) :
    rk1 t x *ᵥ y = fun a => y a + (t : ℂ) * x a * ip x y := by
  funext a
  fin_cases a <;> simp [rk1, Matrix.mulVec, dotProduct, ip, Fin.sum_univ_three] <;> ring

/-- `‖(I + t x x*) y‖² = ‖y‖² + (2t + t² ‖x‖²) |⟨x, y⟩|²`. -/
lemma nsq_rk1 (t : ℝ) (x y : Fin 3 → ℂ) :
    nsq (rk1 t x *ᵥ y) = nsq y + (2 * t + t ^ 2 * nsq x) * hh x y := by
  apply Complex.ofReal_injective
  push_cast
  rw [nsq_ofReal, nsq_ofReal, nsq_ofReal, rk1_mulVec]
  have hh' : (hh x y : ℂ) = ip x y * conj (ip x y) := by
    simp [hh, Complex.mul_conj]
  rw [hh']
  simp only [ip, Fin.sum_univ_three, map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

lemma whiten_exists {n : ℕ} (y : Fin n → Fin 3 → ℂ) (x : Fin 3 → ℂ)
    (hG : ∀ r s, ∑ j, y j r * conj (y j s) = (if r = s then 1 else 0) - x r * conj (x s))
    (hw1 : nsq x < 1) :
    ∃ t : ℝ, IsTight (fun j => rk1 t x *ᵥ y j) ∧
      D4 (fun j => rk1 t x *ᵥ y j) * (1 - nsq x) ^ 2 = D4 y ∧
      (2 * t + t ^ 2 * nsq x) * (1 - nsq x) = 1 := by
  set w := nsq x with hwdef
  have hw0 : 0 ≤ w := nsq_nonneg x
  have h1w : 0 < 1 - w := by linarith
  set s : ℝ := (Real.sqrt (1 - w))⁻¹ with hsdef
  have hs2 : s ^ 2 * (1 - w) = 1 := by
    rw [hsdef, inv_pow, Real.sq_sqrt h1w.le, inv_mul_cancel₀ h1w.ne']
  have hspos : 0 < s := by rw [hsdef]; positivity
  clear_value s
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
  refine ⟨t, ?_, ?_, by linear_combination hrel⟩
  · set B := rk1 t x with hB
    have hwC : (w : ℂ) = ∑ r, x r * conj (x r) := nsq_ofReal x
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
  · rw [D4_mulVec, det_rk1, ← hwdef]
    have hn : Complex.normSq (1 + (t : ℂ) * (w : ℂ)) = s ^ 2 := by
      rw [show (1 : ℂ) + t * w = ((1 + t * w : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal,
        hts]
      ring
    rw [hn]
    have : (1 - w) ^ 2 * (s ^ 2) ^ 2 = 1 := by rw [← mul_pow, mul_comm, hs2]; norm_num
    linear_combination D4 y * this

/-! ### Frame facts for `N + 1` columns -/

lemma tight_nsq_le {n : ℕ} {x : Fin n → Fin 3 → ℂ} (hx : IsTight x) (m : Fin n) :
    nsq (x m) ≤ 1 := by
  have hT1 := isTight_wtight hx
  have h := sum_w_hh hT1 (x m)
  simp only [one_mul] at h
  have hle : hh (x m) (x m) ≤ ∑ j, hh (x m) (x j) :=
    Finset.single_le_sum (f := fun j => hh (x m) (x j)) (fun j _ => hh_nonneg _ _)
      (Finset.mem_univ m)
  rw [hh_self, h] at hle
  nlinarith [nsq_nonneg (x m)]

lemma tight_sum_nsq {n : ℕ} {x : Fin n → Fin 3 → ℂ} (hx : IsTight x) : ∑ m, nsq (x m) = 3 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [nsq_ofReal]
  rw [Finset.sum_comm]
  have : ∀ r, ∑ m, x m r * conj (x m r) = 1 := by
    intro r; have h := hx r r; simpa [RCLike.star_def] using h
  simp [this]

lemma tight_hh_sum {n : ℕ} {x : Fin n → Fin 3 → ℂ} (hx : IsTight x) (a : Fin 3 → ℂ) :
    ∑ j, hh a (x j) = nsq a := by
  have h := sum_w_hh (isTight_wtight hx) a
  simpa using h

lemma deletion_gram {N : ℕ} {x : Fin (N + 1) → Fin 3 → ℂ} (hx : IsTight x) (m : Fin (N + 1)) :
    ∀ r s, ∑ j : Fin N, x (m.succAbove j) r * conj (x (m.succAbove j) s) =
      (if r = s then 1 else 0) - x m r * conj (x m s) := by
  intro r s
  have h := hx r s
  rw [Fin.sum_univ_succAbove _ m] at h
  simp only [RCLike.star_def] at h
  rw [← h]; ring

/-- Per deletion: `(1 - wₘ)² c ≤ D₄(deletion)` from a bound `c` for `N` columns. -/
lemma del_ge {N : ℕ} {x : Fin (N + 1) → Fin 3 → ℂ} (hx : IsTight x) (c : ℝ) (hc : 0 ≤ c)
    (hb : ∀ Φ : Matrix (Fin 3) (Fin N) ℂ, IsParseval Φ → c ≤ D4 (cols Φ)) (m : Fin (N + 1)) :
    (1 - nsq (x m)) ^ 2 * c ≤ D4 (fun j : Fin N => x (m.succAbove j)) := by
  rcases lt_or_eq_of_le (tight_nsq_le hx m) with hlt | heq
  · obtain ⟨t, hT, hD, -⟩ := whiten_exists _ _ (deletion_gram hx m) hlt
    have h := hb (Matrix.of fun r j => (rk1 t (x m) *ᵥ x (m.succAbove j)) r)
      ((isParseval_cols_iff _).2 (by exact hT))
    have hc' : cols (Matrix.of fun r j => (rk1 t (x m) *ᵥ x (m.succAbove j)) r) =
        fun j => rk1 t (x m) *ᵥ x (m.succAbove j) := by
      funext j r; simp [cols]
    rw [hc'] at h
    rw [← hD]
    nlinarith [sq_nonneg (1 - nsq (x m))]
  · rw [heq]; simp only [sub_self]; norm_num; exact D4_nonneg _

lemma del_gt {N : ℕ} {x : Fin (N + 1) → Fin 3 → ℂ} (hx : IsTight x) (c : ℝ)
    (hb : ∀ Φ : Matrix (Fin 3) (Fin N) ℂ, IsParseval Φ → c < D4 (cols Φ)) (m : Fin (N + 1))
    (hlt : nsq (x m) < 1) :
    (1 - nsq (x m)) ^ 2 * c < D4 (fun j : Fin N => x (m.succAbove j)) := by
  obtain ⟨t, hT, hD, -⟩ := whiten_exists _ _ (deletion_gram hx m) hlt
  have h := hb (Matrix.of fun r j => (rk1 t (x m) *ᵥ x (m.succAbove j)) r)
    ((isParseval_cols_iff _).2 (by exact hT))
  have hc' : cols (Matrix.of fun r j => (rk1 t (x m) *ᵥ x (m.succAbove j)) r) =
      fun j => rk1 t (x m) *ᵥ x (m.succAbove j) := by
    funext j r; simp [cols]
  rw [hc'] at h
  rw [← hD]
  have hp : 0 < (1 - nsq (x m)) ^ 2 := pow_pos (by linarith) 2
  have := mul_lt_mul_of_pos_left h hp
  linarith

/-- Cauchy–Schwarz on the `N + 1` numbers `1 - wₘ`, which sum to `N - 2`. -/
lemma cs_deficits {N : ℕ} {x : Fin (N + 1) → Fin 3 → ℂ} (hx : IsTight x) :
    ((N : ℝ) - 2) ^ 2 ≤ ((N : ℝ) + 1) * ∑ m, (1 - nsq (x m)) ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (N + 1))))
    (f := fun m => 1 - nsq (x m))
  have hs : ∑ m : Fin (N + 1), (1 - nsq (x m)) = (N : ℝ) - 2 := by
    rw [Finset.sum_sub_distrib, tight_sum_nsq hx]; simp; ring
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  rw [hs] at hcs
  push_cast at hcs
  linarith

theorem deletion_ge {N : ℕ} (hN : 3 ≤ N) (c : ℝ) (hc : 0 ≤ c)
    (hb : ∀ Φ : Matrix (Fin 3) (Fin N) ℂ, IsParseval Φ → c ≤ D4 (cols Φ))
    {x : Fin (N + 1) → Fin 3 → ℂ} (hx : IsTight x) :
    c * ((N : ℝ) - 2) / ((N : ℝ) + 1) ≤ D4 x := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum := D4_sum_deletions x
  have hle : ∑ m, (1 - nsq (x m)) ^ 2 * c ≤ ∑ m : Fin (N + 1), D4 (fun j : Fin N => x (m.succAbove j)) :=
    Finset.sum_le_sum fun m _ => del_ge hx c hc hb m
  rw [hsum, ← Finset.sum_mul] at hle
  have hcs := cs_deficits hx
  rw [div_le_iff₀ (by linarith)]
  have h2 : 0 < (N : ℝ) - 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcs hc]

theorem deletion_gt {N : ℕ} (hN : 3 ≤ N) (c : ℝ) (hc : 0 ≤ c)
    (hb : ∀ Φ : Matrix (Fin 3) (Fin N) ℂ, IsParseval Φ → c < D4 (cols Φ))
    {x : Fin (N + 1) → Fin 3 → ℂ} (hx : IsTight x) :
    c * ((N : ℝ) - 2) / ((N : ℝ) + 1) < D4 x := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum := D4_sum_deletions x
  -- some column has `w < 1`, since `∑ (1 - wₘ) = N - 2 > 0`
  obtain ⟨m0, hm0⟩ : ∃ m, nsq (x m) < 1 := by
    by_contra h
    push_neg at h
    have := tight_sum_nsq hx
    have : ∑ m : Fin (N + 1), (1 : ℝ) ≤ ∑ m, nsq (x m) := Finset.sum_le_sum fun m _ => h m
    simp at this
    linarith
  have hlt : ∑ m, (1 - nsq (x m)) ^ 2 * c <
      ∑ m : Fin (N + 1), D4 (fun j : Fin N => x (m.succAbove j)) :=
    Finset.sum_lt_sum (fun m _ => del_ge hx c hc (fun Φ hΦ => (hb Φ hΦ).le) m)
      ⟨m0, Finset.mem_univ _, del_gt hx c hb m0 hm0⟩
  rw [hsum, ← Finset.sum_mul] at hlt
  have hcs := cs_deficits hx
  rw [div_lt_iff₀ (by linarith)]
  have h2 : 0 < (N : ℝ) - 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcs hc]

/-- What equality in `deletion_ge` forces: equal column norms `3/(N+1)`, and every whitened
deletion attains the bound `c`. -/
theorem deletion_eq {N : ℕ} (hN : 3 ≤ N) (c : ℝ) (hc : 0 < c)
    (hb : ∀ Φ : Matrix (Fin 3) (Fin N) ℂ, IsParseval Φ → c ≤ D4 (cols Φ))
    {x : Fin (N + 1) → Fin 3 → ℂ} (hx : IsTight x)
    (hD : D4 x ≤ c * ((N : ℝ) - 2) / ((N : ℝ) + 1)) :
    ∀ m, nsq (x m) = 3 / ((N : ℝ) + 1) ∧
      ∃ t : ℝ, IsTight (fun j : Fin N => rk1 t (x m) *ᵥ x (m.succAbove j)) ∧
        D4 (fun j : Fin N => rk1 t (x m) *ᵥ x (m.succAbove j)) = c ∧
        (2 * t + t ^ 2 * nsq (x m)) * (1 - nsq (x m)) = 1 := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < N + 1 := by linarith
  have hsum := D4_sum_deletions x
  set a : Fin (N + 1) → ℝ := fun m => 1 - nsq (x m) with ha
  set d : Fin (N + 1) → ℝ := fun m => D4 (fun j : Fin N => x (m.succAbove j)) - a m ^ 2 * c
    with hd
  have hd0 : ∀ m, 0 ≤ d m := fun m => by
    simp only [hd, ha]; linarith [del_ge hx c hc.le hb m]
  have hsa : ∑ m, a m = (N : ℝ) - 2 := by
    simp only [ha]; rw [Finset.sum_sub_distrib, tight_sum_nsq hx]; simp; ring
  set μ : ℝ := ((N : ℝ) - 2) / ((N : ℝ) + 1) with hμ
  -- `∑ (a - μ)² = ∑ a² - (N-2)²/(N+1)`
  have hvar : ∑ m, (a m - μ) ^ 2 = ∑ m, a m ^ 2 - ((N : ℝ) - 2) ^ 2 / ((N : ℝ) + 1) := by
    have e : ∀ m, (a m - μ) ^ 2 = a m ^ 2 - 2 * μ * a m + μ ^ 2 := fun m => by ring
    rw [Finset.sum_congr rfl fun m _ => e m, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsa]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hμ]; push_cast; field_simp; ring
  have htot : ∑ m, d m + c * ∑ m, (a m - μ) ^ 2 = ((N : ℝ) - 2) * D4 x -
      c * ((N : ℝ) - 2) ^ 2 / ((N : ℝ) + 1) := by
    rw [hvar]
    simp only [hd, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsum]; ring
  have hle0 : ((N : ℝ) - 2) * D4 x - c * ((N : ℝ) - 2) ^ 2 / ((N : ℝ) + 1) ≤ 0 := by
    have h2 : 0 ≤ (N : ℝ) - 2 := by linarith
    have := mul_le_mul_of_nonneg_left hD h2
    have e : ((N : ℝ) - 2) * (c * ((N : ℝ) - 2) / ((N : ℝ) + 1)) =
        c * ((N : ℝ) - 2) ^ 2 / ((N : ℝ) + 1) := by ring
    linarith
  have hS1 : 0 ≤ ∑ m, d m := Finset.sum_nonneg fun m _ => hd0 m
  have hS2 : 0 ≤ ∑ m, (a m - μ) ^ 2 := Finset.sum_nonneg fun m _ => sq_nonneg _
  have hz1 : ∑ m, d m = 0 := by nlinarith
  have hz2 : ∑ m, (a m - μ) ^ 2 = 0 := by nlinarith
  have hdm : ∀ m, d m = 0 := fun m =>
    (Finset.sum_eq_zero_iff_of_nonneg fun m _ => hd0 m).1 hz1 m (Finset.mem_univ m)
  have ham : ∀ m, a m = μ := fun m => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => sq_nonneg (a m - μ)).1 hz2 m
      (Finset.mem_univ m)
    nlinarith [sq_nonneg (a m - μ)]
  intro m
  have hw : nsq (x m) = 3 / ((N : ℝ) + 1) := by
    have := ham m
    simp only [ha, hμ] at this
    field_simp at this ⊢
    linarith
  refine ⟨hw, ?_⟩
  have hlt : nsq (x m) < 1 := by
    rw [hw, div_lt_one hN1]; linarith
  obtain ⟨t, hT, hDt, hrel⟩ := whiten_exists _ _ (deletion_gram hx m) hlt
  refine ⟨t, hT, ?_, hrel⟩
  have h0 := hdm m
  simp only [hd, ha] at h0
  have hpos : 0 < (1 - nsq (x m)) ^ 2 := pow_pos (by linarith) 2
  rw [← hDt] at h0
  have : (D4 (fun j : Fin N => rk1 t (x m) *ᵥ x (m.succAbove j)) - c) * (1 - nsq (x m)) ^ 2 = 0 := by
    linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h hpos.ne'

end SharpMoment39

