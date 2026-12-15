module

public import SharpMoment38.LowSetup
public import SharpMoment38.LowBound

/-!
# Low-energy case: `E ≤ 17/10` implies `Y ≥ 64/27`
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset ComplexConjugate

variable {n : ℕ} {w : Fin n → ℝ} {u : Fin n → Fin 3 → ℂ}

/-! ### Symmetries of the frame tensor -/

lemma Ften_sym1 (a b c d : Fin 3) : Ften w u a b c d = Ften w u b a c d := by
  unfold Ften; exact Finset.sum_congr rfl fun i _ => by ring

lemma Ften_sym2 (a b c d : Fin 3) : Ften w u a b c d = Ften w u a b d c := by
  unfold Ften; exact Finset.sum_congr rfl fun i _ => by ring

lemma Ften_conj (a b c d : Fin 3) : Ften w u c d a b = conj (Ften w u a b c d) := by
  unfold Ften
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

lemma sum_swap_two_four {α β : Type*} [Fintype α] [Fintype β]
    (f : α → α → β → β → β → β → ℂ) :
    ∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, f i j a b c d =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, f i j a b c d := by
  have e1 : ∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, f i j a b c d =
      ∑ p : α × α, ∑ q : β × β × β × β, f p.1 p.2 q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have e2 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, f i j a b c d =
      ∑ q : β × β × β × β, ∑ p : α × α, f p.1 p.2 q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  rw [e1, e2, Finset.sum_comm]

/-- The energy as a contraction of the frame tensor. -/
lemma EE_eq_F :
    ((EE w u : ℝ) : ℂ) = ∑ a, ∑ b, ∑ c, ∑ d, Ften w u a b c d * Ften w u c d a b := by
  have key : ∀ i j, ((w i * (w j * hh (u i) (u j) ^ 2) : ℝ) : ℂ) =
      ∑ a, ∑ b, ∑ c, ∑ d, ((w i : ℂ) * u i a * u i b * conj (u i c) * conj (u i d)) *
        ((w j : ℂ) * u j c * u j d * conj (u j a) * conj (u j b)) := by
    intro i j
    have h : ((hh (u i) (u j) : ℝ) : ℂ) = ip (u i) (u j) * conj (ip (u i) (u j)) := by
      rw [hh, Complex.mul_conj]
    push_cast
    rw [h]
    simp only [ip, Fin.sum_univ_three, map_add, map_mul, Complex.conj_conj]
    ring
  have lhs : ((EE w u : ℝ) : ℂ) = ∑ i, ∑ j, ((w i * (w j * hh (u i) (u j) ^ 2) : ℝ) : ℂ) := by
    simp only [EE, ee, Finset.mul_sum]
    push_cast
    rfl
  rw [lhs]
  simp only [key]
  rw [sum_swap_two_four]
  simp only [Ften, Finset.sum_mul_sum]

/-! ### Parametrizing the tensor in the diagonal case -/

lemma low_param (hT : WTight w u) (hu : ∀ i, nsq (u i) = 1)
    (lam : Fin 3 → ℝ) (hlam : lam ≠ 0)
    (hnull : ∀ i, ∑ r, lam r * Complex.normSq (u i r) = 0) :
    ∃ z k0 k1 : ℝ, ∃ x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℂ,
      (∑ i, w i * (∑ r, (Complex.normSq (u i r) - 1 / 3) * (dv lam r)) ^ 2 /
          ∑ b, dv lam b ^ 2 = z) ∧
      k0 ^ 2 + k1 ^ 2 + (k0 + k1) ^ 2 = 1 ∧
      Ften w u = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0)
        (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) := by
  classical
  set p : Fin n → Fin 3 → ℝ := fun i r => Complex.normSq (u i r) with hp
  have hcol : ∀ r, ∑ i, w i * p i r = 1 := by
    intro r
    have h := hT r r
    rw [if_pos rfl] at h
    have h2 : ((∑ i, w i * p i r : ℝ) : ℂ) = 1 := by
      rw [← h]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hp, ← Complex.mul_conj]
      ring
    exact_mod_cast h2
  have hrow : ∀ i, ∑ r, p i r = 1 := fun i => by simpa [nsq, hp] using hu i
  have hw3 : ∑ i, w i = 3 := by
    have h := Finset.sum_congr rfl fun r (_ : r ∈ (Finset.univ : Finset (Fin 3))) => hcol r
    rw [Finset.sum_comm] at h
    simp only [← Finset.mul_sum, hrow, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] at h
    simpa using h
  have hnull' : ∀ i, ∑ r, lam r * p i r = 0 := hnull
  have hlsum : ∑ r, lam r = 0 := by
    have h : ∑ i, w i * ∑ r, lam r * p i r = 0 := by simp [hnull']
    have e : ∑ i, w i * ∑ r, lam r * p i r = ∑ r, lam r * ∑ i, w i * p i r := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring
    rw [e] at h
    simpa [hcol] using h
  set d : Fin 3 → ℝ := dv lam with hd
  set N : ℝ := ∑ b, d b ^ 2 with hN
  have hNpos : 0 < N := by
    by_contra hcon
    push Not at hcon
    apply hlam
    simp only [hN, hd, dv, Fin.sum_univ_three, Matrix.cons_val] at hcon
    simp only [Fin.sum_univ_three] at hlsum
    have h1 : (lam 1 - lam 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (lam 1 - lam 2), sq_nonneg (lam 2 - lam 0), sq_nonneg (lam 0 - lam 1)]
    have h2 : (lam 2 - lam 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (lam 1 - lam 2), sq_nonneg (lam 2 - lam 0), sq_nonneg (lam 0 - lam 1)]
    have h1' := (pow_eq_zero_iff two_ne_zero).1 h1
    have h2' := (pow_eq_zero_iff two_ne_zero).1 h2
    funext r
    fin_cases r <;> simp <;> linarith
  set sN := Real.sqrt N with hsN
  have hsNpos : 0 < sN := Real.sqrt_pos.2 hNpos
  have hsN2 : sN * sN = N := Real.mul_self_sqrt hNpos.le
  set k : Fin 3 → ℝ := fun b => d b / sN with hk
  have hdsum : ∑ b, d b = 0 := by
    simp only [hd, dv, Fin.sum_univ_three, Matrix.cons_val]; ring
  have hk2 : k 2 = -k 0 - k 1 := by
    simp only [Fin.sum_univ_three] at hdsum
    simp only [hk]
    field_simp
    linarith
  have hksq : k 0 ^ 2 + k 1 ^ 2 + (k 0 + k 1) ^ 2 = 1 := by
    have e : (k 0 + k 1) ^ 2 = k 2 ^ 2 := by rw [hk2]; ring
    rw [e]
    have : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = N / (sN * sN) := by
      simp only [hk, hN, Fin.sum_univ_three]
      field_simp
    rw [this, hsN2, div_self hNpos.ne']
  -- the profile `p i r = 1/3 + ξ i k r`
  set ξ : Fin n → ℝ := fun i => (∑ r, (p i r - 1 / 3) * d r) / sN with hξ
  have hpform : ∀ i a, p i a = 1 / 3 + ξ i * k a := by
    intro i a
    have hS : ∑ b, (p i b - 1 / 3) = 0 := by
      rw [Finset.sum_sub_distrib, hrow i]; norm_num
    have hP : ∑ b, lam b * (p i b - 1 / 3) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hnull' i, ← Finset.sum_mul, hlsum]; ring
    have h := proj3 lam (fun b => p i b - 1 / 3) hS hP a
    have e : (∑ b, dv lam b * (p i b - 1 / 3)) = ∑ r, (p i r - 1 / 3) * d r := by
      refine Finset.sum_congr rfl fun r _ => ?_; rw [hd]; ring
    rw [e, ← hd, ← hN] at h
    simp only [hξ, hk]
    rw [div_mul_div_comm, hsN2, ← sub_eq_iff_eq_add', eq_div_iff hNpos.ne']
    linear_combination h
  -- weighted moments of `ξ`
  have hξsum : ∑ i, w i * ξ i = 0 := by
    have hka : ∀ a, k a * ∑ i, w i * ξ i = 0 := by
      intro a
      have h := hcol a
      simp only [hpform] at h
      have e : ∑ i, w i * (1 / 3 + ξ i * k a) = 1 / 3 * ∑ i, w i + k a * ∑ i, w i * ξ i := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, hw3] at h
      linarith
    have e : ∑ i, w i * ξ i = (k 0 ^ 2 + k 1 ^ 2 + (k 0 + k 1) ^ 2) * ∑ i, w i * ξ i := by
      rw [hksq, one_mul]
    rw [e, show (k 0 + k 1) = -k 2 by rw [hk2]; ring]
    have h0 := hka 0; have h1 := hka 1; have h2 := hka 2
    linear_combination (k 0) * h0 + (k 1) * h1 + (k 2) * h2
  set z : ℝ := ∑ i, w i * ξ i ^ 2 with hz
  have hzdef : (∑ i, w i * (∑ r, (Complex.normSq (u i r) - 1 / 3) * (dv lam r)) ^ 2 /
      ∑ b, dv lam b ^ 2 = z) := by
    rw [hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs2 : sN ^ 2 = N := by rw [sq, hsN2]
    simp only [hξ, div_pow, hs2, hN, hd, hp]
    ring
  -- complex form of `k`
  have hKv : ∀ a, Kv (k 0 : ℂ) (k 1 : ℂ) a = (k a : ℂ) := by
    intro a
    fin_cases a <;> simp [Kv, hk2]
  -- the diagonal block
  have hG : ∀ a b, Ften w u a b a b = 1 / 3 + (z : ℂ) * Kv (k 0 : ℂ) (k 1 : ℂ) a *
      Kv (k 0 : ℂ) (k 1 : ℂ) b := by
    intro a b
    have h1 : Ften w u a b a b = ((∑ i, w i * (p i a * p i b) : ℝ) : ℂ) := by
      unfold Ften
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hp, ← Complex.mul_conj]
      ring
    have h2 : ∑ i, w i * (p i a * p i b) = 1 / 3 + z * k a * k b := by
      simp only [hpform]
      have e : ∑ i, w i * ((1 / 3 + ξ i * k a) * (1 / 3 + ξ i * k b)) =
          1 / 9 * ∑ i, w i + (k a + k b) / 3 * ∑ i, w i * ξ i +
            k a * k b * ∑ i, w i * ξ i ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, hw3, hξsum, ← hz]
      ring
    rw [h1, h2, hKv, hKv]
    push_cast
    ring
  -- the mixed slices
  have hslice : ∀ a b, a ≠ b → ∀ j, Ften w u a j b j =
      (∑ l, (k l : ℂ) * Ften w u a l b l) * Kv (k 0 : ℂ) (k 1 : ℂ) j := by
    intro a b hab
    have hTab := hT a b
    rw [if_neg hab] at hTab
    have hS : ∑ j, Ften w u a j b j = 0 := by
      unfold Ften
      rw [Finset.sum_comm, ← hTab]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : ∑ j, u i j * conj (u i j) = 1 := by
        rw [← nsq_ofReal, hu i]; simp
      calc ∑ j, (w i : ℂ) * u i a * u i j * conj (u i b) * conj (u i j) =
          (w i : ℂ) * u i a * conj (u i b) * ∑ j, u i j * conj (u i j) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = (w i : ℂ) * u i a * conj (u i b) := by rw [h1, mul_one]
    have hP : ∑ j, (lam j : ℂ) * Ften w u a j b j = 0 := by
      unfold Ften
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have e : ∀ i, ∑ j, (lam j : ℂ) * ((w i : ℂ) * u i a * u i j * conj (u i b) *
          conj (u i j)) = (w i : ℂ) * u i a * conj (u i b) * ((∑ j, lam j * p i j : ℝ) : ℂ) := by
        intro i
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hp, ← Complex.mul_conj]
        ring
      simp only [e, hnull', Complex.ofReal_zero, mul_zero, Finset.sum_const_zero]
    intro j
    have h := proj3 (fun r => (lam r : ℂ)) (fun j => Ften w u a j b j) hS hP j
    have hdC : ∀ r, dv (fun r => (lam r : ℂ)) r = ((d r : ℝ) : ℂ) := by
      intro r; fin_cases r <;> simp [dv, hd]
    simp only [hdC] at h
    have hsC0 : (sN : ℂ) ≠ 0 := by exact_mod_cast hsNpos.ne'
    have hdk : ∀ r, ((d r : ℝ) : ℂ) = (sN : ℂ) * (k r : ℂ) := by
      intro r; simp only [hk]; push_cast; field_simp
    simp only [hdk] at h
    rw [hKv j]
    have hN' : (N : ℂ) = (sN : ℂ) * sN := by rw [← hsN2]; push_cast; ring
    have hsC : (sN : ℂ) ≠ 0 := by exact_mod_cast hsNpos.ne'
    have e2 : (∑ b, ((sN : ℂ) * (k b : ℂ)) ^ 2) = (sN : ℂ) * sN := by
      have : (∑ b, ((sN : ℂ) * (k b : ℂ)) ^ 2) = (((∑ b, d b ^ 2 : ℝ)) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hdk]
      rw [this, ← hN, hN']
    rw [e2] at h
    apply mul_left_cancel₀ (mul_ne_zero hsC hsC)
    rw [h, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  refine ⟨z, k 0, k 1, Ften w u 1 1 2 2, Ften w u 0 0 2 2, Ften w u 0 0 1 1,
    Ften w u 0 0 1 2, Ften w u 1 1 0 2, Ften w u 2 2 0 1,
    ∑ l, (k l : ℂ) * Ften w u 1 l 2 l, ∑ l, (k l : ℂ) * Ften w u 0 l 2 l,
    ∑ l, (k l : ℂ) * Ften w u 0 l 1 l, hzdef, hksq, ?_⟩
  exact tensor_struct (Ften w u) z (k 0) (k 1) (Complex.conj_ofReal _) (Complex.conj_ofReal _)
    _ _ _ _ _ _ _ _ _ Ften_sym1 Ften_sym2 Ften_conj hG rfl rfl rfl rfl rfl rfl
    (hslice 1 2 (by decide)) (hslice 0 2 (by decide)) (hslice 0 1 (by decide))

/-- The low-energy case for a diagonal auxiliary matrix. -/
theorem low_energy_diag (hw : ∀ i, 0 ≤ w i) (hT : WTight w u) (hu : ∀ i, nsq (u i) = 1)
    (lam : Fin 3 → ℝ) (hlam : lam ≠ 0)
    (hnull : ∀ i, ∑ r, lam r * Complex.normSq (u i r) = 0)
    (hE : EE w u ≤ 17 / 10) : 64 / 27 ≤ Ycore w u := by
  obtain ⟨z, k0, k1, x0, x1, x2, y0, y1, y2, v0, v1, v2, hz, hg, hF⟩ :=
    low_param hT hu lam hlam hnull
  have hz0 : 0 ≤ z := by
    rw [← hz]
    exact Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (hw i) (sq_nonneg _))
      (Finset.sum_nonneg fun b _ => sq_nonneg _)
  have hgC : (k0 : ℂ) ^ 2 + (k1 : ℂ) ^ 2 + ((k0 : ℂ) + (k1 : ℂ)) ^ 2 = 1 := by
    exact_mod_cast hg
  have hEq : EE w u = 43 / 27 + 3 / 2 * (z - 2 / 9) ^ 2 +
      Sr k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 := by
    have h := EE_eq_F (w := w) (u := u)
    rw [hF, E_ident (z : ℂ) (k0 : ℂ) (k1 : ℂ) 0 x0 x1 x2 (conj x0) (conj x1) (conj x2)
      y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) hgC,
      ssq_eq] at h
    have e : (43 / 27 + 3 / 2 * ((z : ℂ) - 2 / 9) ^ 2 +
        ((Sr k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℝ) : ℂ)) =
        ((43 / 27 + 3 / 2 * (z - 2 / 9) ^ 2 + Sr k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [e] at h
    exact_mod_cast h
  have hY : Ycore w u = (Tt (Ften w u) (Ften w u) (Ften w u)).re := by
    rw [← Ycore_eq_Tt, Complex.ofReal_re]
  rw [hY, hF]
  exact low_bound z k0 k1 x0 x1 x2 y0 y1 y2 v0 v1 v2 hz0 hg (by rw [← hEq]; exact hE)

/-- The low-energy case. -/
theorem low_energy {w : Fin 8 → ℝ} {u : Fin 8 → Fin 3 → ℂ} (hw : ∀ i, 0 ≤ w i) (hT : WTight w u) (hu : ∀ i, nsq (u i) = 1)
    (hE : EE w u ≤ 17 / 10) : 64 / 27 ≤ Ycore w u := by
  obtain ⟨t, ht, hnull⟩ := exists_null_herm u
  have hH := Hpar_isHermitian t
  set U : Matrix (Fin 3) (Fin 3) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) with hU
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  set M : Matrix (Fin 3) (Fin 3) ℂ := star U with hM
  have hM1 : star M * M = 1 := by rw [hM, star_star, hU2]
  have hM2 : M * star M = 1 := by rw [hM, star_star, hU1]
  set u' : Fin 8 → Fin 3 → ℂ := fun i => M *ᵥ u i with hu'
  have hT' : WTight w u' := WTight_mulVec M hM2 hT
  have hu'1 : ∀ i, nsq (u' i) = 1 := fun i => by rw [hu', nsq_mulVec M hM1, hu i]
  have hY : Ycore w u' = Ycore w u := Ycore_mulVec M hM1
  have hEE : EE w u' = EE w u := EE_mulVec M hM1
  set lam := hH.eigenvalues with hlam
  have hdec := herm_decomp hH
  have hlam0 : lam ≠ 0 := by
    intro h0
    apply ht
    apply Hpar_eq_zero
    rw [hdec]
    have : diagonal (RCLike.ofReal ∘ hH.eigenvalues) = (0 : Matrix (Fin 3) (Fin 3) ℂ) := by
      rw [← hlam, h0]; ext i j; simp [diagonal]
    rw [this]; simp
  have hnull' : ∀ i, ∑ r, lam r * Complex.normSq (u' i r) = 0 := by
    intro i
    have h := hnull i
    rw [hdec] at h
    have e : star (u i) ⬝ᵥ ((U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U) *ᵥ u i) =
        ((∑ r, lam r * Complex.normSq (u' i r) : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hs : star (u i) ᵥ* U = star (u' i) := by
        rw [hu', hM, Matrix.star_mulVec, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_conjTranspose]
      rw [hs]
      simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply]
      push_cast
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Complex.mul_conj]
      simp only [Pi.star_apply, RCLike.star_def, hlam]
      have hur : (star U *ᵥ u i) r = u' i r := rfl
      rw [hur, mul_left_comm, mul_comm ((starRingEnd ℂ) (u' i r))]
      try rfl
    rw [e] at h
    exact_mod_cast h
  rw [← hY]
  exact low_energy_diag hw hT' hu'1 lam hlam0 hnull' (by rw [hEE]; exact hE)

end SharpMoment38
