module

public import SharpMoment38.Frame
public import SharpMoment38.Spectral

/-!
# The high-energy case: `E ≥ 17/10` implies `Y ≥ 64/27`
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset ComplexConjugate

/-- `x ↦ det(u, x, y)` factors as a `2 × 2` determinant of two linear forms. -/
lemma detv_factor (u : Fin 3 → ℂ) (hu : nsq u = 1) :
    ∃ p q : Fin 3 → ℂ, ∀ x y : Fin 3 → ℂ, detv u x y =
      (∑ r, p r * x r) * (∑ r, q r * y r) - (∑ r, p r * y r) * (∑ r, q r * x r) := by
  by_cases h2 : u 2 = 0
  · by_cases h1 : u 1 = 0
    · have h0 : u 0 ≠ 0 := by
        intro h0
        have : nsq u = 0 := by simp [nsq, Fin.sum_univ_three, h0, h1, h2]
        rw [hu] at this; exact one_ne_zero this
      refine ⟨![-u 1, u 0, 0], ![-u 2 / u 0, 0, 1], fun x y => ?_⟩
      simp only [detv, Fin.sum_univ_three]
      simp
      field_simp
      ring
    · refine ⟨![0, -u 2, u 1], ![1, -u 0 / u 1, 0], fun x y => ?_⟩
      simp only [detv, Fin.sum_univ_three]
      simp
      field_simp
      ring
  · refine ⟨![u 2, 0, -u 0], ![0, 1, -u 1 / u 2], fun x y => ?_⟩
    simp only [detv, Fin.sum_univ_three]
    simp
    field_simp
    ring

lemma normSq_two_by_two (a1 b1 a2 b2 : ℂ) :
    Complex.normSq (a1 * b2 - a2 * b1) =
      Complex.normSq a1 * Complex.normSq b2 + Complex.normSq a2 * Complex.normSq b1 -
        2 * ((a1 * conj b1).re * (a2 * conj b2).re + (a1 * conj b1).im * (a2 * conj b2).im) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Spectral bound for a traceless real symmetric matrix of signature at most `(1, 3)`. -/
lemma spec_bound (V : Fin 4 → Fin 8 → ℝ) (D : Matrix (Fin 8) (Fin 8) ℝ)
    (hD : ∀ j k, D j k = V 0 j * V 0 k - V 1 j * V 1 k - V 2 j * V 2 k - V 3 j * V 3 k)
    (htr : ∑ j, D j j = 0) (v : Fin 8 → ℝ) :
    4 / 3 * ∑ j, (D *ᵥ v) j ^ 2 ≤ (∑ j, v j ^ 2) * ∑ j, ∑ k, D j k ^ 2 := by
  classical
  have hA : D.IsHermitian := by
    ext j k
    simp only [conjTranspose_apply, star_trivial, hD]
    ring
  set lam := hA.eigenvalues with hlam
  have hsum : ∑ m, lam m = 0 := by
    have := herm_trace hA
    simp only [RCLike.ofReal_real_eq_id, id] at this
    rw [← this]
    simpa [Matrix.trace] using htr
  have hfrob : ∑ j, ∑ k, D j k ^ 2 = ∑ m, lam m ^ 2 := by
    have := herm_frob hA
    simp only [star_trivial, RCLike.ofReal_real_eq_id, id] at this
    rw [← this]
    simp [pow_two]
  -- rank at most four
  set Vm : Matrix (Fin 4) (Fin 8) ℝ := Matrix.of V with hVm
  set Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1] with hQ
  have hDeq : D = Vmᵀ * (Q * Vm) := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hVm, hQ, Matrix.of_apply,
      Matrix.diagonal_apply, Fin.sum_univ_four, hD]
    simp
    ring
  have hrank : D.rank ≤ 4 := by
    rw [hDeq]
    calc (Vmᵀ * (Q * Vm)).rank ≤ Vmᵀ.rank := Matrix.rank_mul_le_left _ _
      _ ≤ 4 := by simpa using Matrix.rank_le_width Vmᵀ
  have hZ : Fintype.card {m // lam m ≠ 0} ≤ 4 := by
    rw [← hA.rank_eq_card_non_zero_eigs]; exact hrank
  -- quadratic form through `V`
  have hquad : ∀ x : Fin 8 → ℝ, x ⬝ᵥ (D *ᵥ x) =
      (∑ j, V 0 j * x j) ^ 2 - (∑ j, V 1 j * x j) ^ 2 - (∑ j, V 2 j * x j) ^ 2 -
        (∑ j, V 3 j * x j) ^ 2 := by
    intro x
    have h : ∀ j, x j * (D *ᵥ x) j = ∑ k, ((V 0 j * x j) * (V 0 k * x k) -
        (V 1 j * x j) * (V 1 k * x k) - (V 2 j * x j) * (V 2 k * x k) -
        (V 3 j * x j) * (V 3 k * x k)) := by
      intro j
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hD]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp only [dotProduct, h, Finset.sum_sub_distrib, pow_two, Finset.sum_mul_sum]
  -- eigenvectors
  set e : Fin 8 → Fin 8 → ℝ := fun m => ⇑(hA.eigenvectorBasis m) with he
  have hev : ∀ m, D *ᵥ e m = lam m • e m := fun m => hA.mulVec_eigenvectorBasis m
  have horth : ∀ m m', e m ⬝ᵥ e m' = if m = m' then 1 else 0 := by
    intro m m'
    have := hA.eigenvectorBasis.orthonormal
    rw [orthonormal_iff_ite] at this
    have h := this m m'
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [star_trivial] at h
    rw [dotProduct_comm] at h
    simpa [he] using h
  -- at most one positive eigenvalue
  have hpos : ∀ p q, 0 < lam p → 0 < lam q → p = q := by
    intro p q hp hq
    by_contra hpq
    set α := ∑ j, V 0 j * e q j
    set β := -(∑ j, V 0 j * e p j)
    set x : Fin 8 → ℝ := fun j => α * e p j + β * e q j with hx
    have hx0 : ∑ j, V 0 j * x j = 0 := by
      simp only [hx, mul_add, Finset.sum_add_distrib]
      simp only [show ∀ j, V 0 j * (α * e p j) = α * (V 0 j * e p j) from fun j => by ring,
        show ∀ j, V 0 j * (β * e q j) = β * (V 0 j * e q j) from fun j => by ring,
        ← Finset.mul_sum]
      simp only [α, β]; ring
    have hDx : D *ᵥ x = fun j => α * lam p * e p j + β * lam q * e q j := by
      have : x = α • e p + β • e q := by ext j; simp [hx]
      rw [this, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hev, hev]
      ext j; simp; ring
    have hval : x ⬝ᵥ (D *ᵥ x) = α ^ 2 * lam p + β ^ 2 * lam q := by
      rw [hDx]
      have hpp := horth p p; have hqq := horth q q; have hpq' := horth p q
      have hqp := horth q p
      simp only [if_pos rfl, if_neg hpq, if_neg (Ne.symm hpq)] at hpp hqq hpq' hqp
      simp only [dotProduct, hx] at hpp hqq hpq' hqp ⊢
      have : ∀ j, (α * e p j + β * e q j) * (α * lam p * e p j + β * lam q * e q j) =
          α ^ 2 * lam p * (e p j * e p j) + α * β * lam q * (e p j * e q j) +
          β * α * lam p * (e q j * e p j) + β ^ 2 * lam q * (e q j * e q j) := fun j => by ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hpp, hqq, hpq', hqp]
      simp
    have hle : x ⬝ᵥ (D *ᵥ x) ≤ 0 := by
      rw [hquad, hx0]
      nlinarith [sq_nonneg (∑ j, V 1 j * x j), sq_nonneg (∑ j, V 2 j * x j),
        sq_nonneg (∑ j, V 3 j * x j)]
    by_cases hab : α = 0 ∧ β = 0
    · -- then `e p` itself has zero `V₀` coordinate
      have hep : ∑ j, V 0 j * e p j = 0 := by
        have := hab.2; simp only [β, neg_eq_zero] at this; exact this
      have hq1 : e p ⬝ᵥ (D *ᵥ e p) = lam p := by
        rw [hev]; simp [dotProduct_smul, horth]
      have hle2 : e p ⬝ᵥ (D *ᵥ e p) ≤ 0 := by
        rw [hquad, hep]
        nlinarith [sq_nonneg (∑ j, V 1 j * e p j), sq_nonneg (∑ j, V 2 j * e p j),
          sq_nonneg (∑ j, V 3 j * e p j)]
      linarith
    · have : 0 < α ^ 2 * lam p + β ^ 2 * lam q := by
        rcases not_and_or.1 hab with ha | hb
        · have h1 : 0 < α ^ 2 := lt_of_le_of_ne (sq_nonneg α) (Ne.symm (pow_ne_zero 2 ha))
          nlinarith [mul_pos h1 hp, mul_nonneg (sq_nonneg β) hq.le]
        · have h1 : 0 < β ^ 2 := lt_of_le_of_ne (sq_nonneg β) (Ne.symm (pow_ne_zero 2 hb))
          nlinarith [mul_pos h1 hq, mul_nonneg (sq_nonneg α) hp.le]
      linarith
  -- eigenvalue bound
  have hbnd : ∀ m, lam m ^ 2 ≤ 3 / 4 * ∑ l, lam l ^ 2 := by
    set Z := Finset.univ.filter (fun l => lam l ≠ 0) with hZdef
    have hZcard : Z.card ≤ 4 := by
      rw [hZdef, ← Fintype.card_subtype]; exact hZ
    have hsq0 : ∀ S : Finset (Fin 8), 0 ≤ ∑ l ∈ S, lam l ^ 2 :=
      fun S => Finset.sum_nonneg fun l _ => sq_nonneg _
    have herase : ∀ p, ∑ l ∈ Finset.univ.erase p, lam l = - lam p := by
      intro p
      have := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ p)
      linarith
    have herase2 : ∀ p, ∑ l ∈ Finset.univ.erase p, lam l ^ 2 = ∑ l, lam l ^ 2 - lam p ^ 2 := by
      intro p
      have := Finset.add_sum_erase Finset.univ (fun l => lam l ^ 2) (Finset.mem_univ p)
      linarith
    have hposbnd : ∀ p, 0 < lam p → 4 * lam p ^ 2 ≤ 3 * ∑ l, lam l ^ 2 := by
      intro p hp
      set S := (Finset.univ.erase p).filter (fun l => lam l ≠ 0) with hSdef
      have hSZ : S = Z.erase p := by
        rw [hSdef, hZdef, Finset.filter_erase]
      have hpZ : p ∈ Z := by
        rw [hZdef, Finset.mem_filter]; exact ⟨Finset.mem_univ p, hp.ne'⟩
      have hS : S.card ≤ 3 := by
        rw [hSZ, Finset.card_erase_of_mem hpZ]; omega
      have hrest : ∑ l ∈ S, lam l = - lam p := by
        rw [hSdef, Finset.sum_filter_ne_zero, herase]
      have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := lam)
      rw [hrest] at hcs
      have hsub : ∑ l ∈ S, lam l ^ 2 ≤ ∑ l ∈ Finset.univ.erase p, lam l ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun l _ _ => sq_nonneg _)
      rw [herase2] at hsub
      have hcard : (S.card : ℝ) ≤ 3 := by exact_mod_cast hS
      have h0 := hsq0 S
      nlinarith
    intro m
    by_cases hm : 0 < lam m
    · have := hposbnd m hm; linarith
    · push Not at hm
      by_cases hex : ∃ p, 0 < lam p
      · obtain ⟨p, hp⟩ := hex
        have hother : ∀ l, l ≠ p → lam l ≤ 0 := by
          intro l hl
          by_contra h; push Not at h
          exact hl (hpos l p h hp)
        have hmp : m ≠ p := by intro h; rw [h] at hm; linarith
        have hge : -lam m ≤ ∑ l ∈ Finset.univ.erase p, -lam l :=
          Finset.single_le_sum (f := fun l => -lam l)
            (fun l hl => by have := hother l (Finset.ne_of_mem_erase hl); linarith)
            (Finset.mem_erase.2 ⟨hmp, Finset.mem_univ m⟩)
        rw [Finset.sum_neg_distrib, herase, neg_neg] at hge
        have h1 := hposbnd p hp
        nlinarith
      · push Not at hex
        have hall := (Finset.sum_eq_zero_iff_of_nonpos (fun l _ => hex l)).1 hsum m
          (Finset.mem_univ m)
        rw [hall]
        have := hsq0 Finset.univ
        nlinarith
  have key := herm_mulVec_norm_le hA hbnd v
  simp only [star_trivial, dotProduct, RCLike.re_to_real] at key
  rw [hfrob]
  have e1 : ∑ j, (D *ᵥ v) j * (D *ᵥ v) j = ∑ j, (D *ᵥ v) j ^ 2 := by simp [pow_two]
  have e2 : ∑ j, v j * v j = ∑ j, v j ^ 2 := by simp [pow_two]
  rw [e1, e2] at key
  nlinarith [key]

variable {w : Fin 8 → ℝ} {u : Fin 8 → Fin 3 → ℂ}

/-- The per-index bound `(3 - wᵢ) ∑ⱼₖ wⱼ wₖ dᵢⱼₖ² ≥ (4/3)(1 + eᵢ)`. -/
lemma Ti_bound (hw : ∀ i, 0 ≤ w i) (hT : WTight w u) (hu : ∀ i, nsq (u i) = 1) (i : Fin 8) :
    4 / 3 * (1 + ee w u i) ≤
      (3 - w i) * ∑ j, ∑ k, w j * w k * dd (u i) (u j) (u k) ^ 2 := by
  obtain ⟨p, q, hpq⟩ := detv_factor (u i) (hu i)
  set α : Fin 8 → ℂ := fun j => ∑ r, p r * u j r with hα
  set β : Fin 8 → ℂ := fun j => ∑ r, q r * u j r with hβ
  set f : Fin 4 → Fin 8 → ℝ := fun r j =>
    ![Complex.normSq (α j) + Complex.normSq (β j), Complex.normSq (α j) - Complex.normSq (β j),
      2 * (α j * conj (β j)).re, 2 * (α j * conj (β j)).im] r with hf
  set V : Fin 4 → Fin 8 → ℝ := fun r j => Real.sqrt (w j) * f r j with hV
  set D : Matrix (Fin 8) (Fin 8) ℝ :=
    Matrix.of fun j k => 2 * (Real.sqrt (w j) * Real.sqrt (w k) * dd (u i) (u j) (u k)) with hDdef
  have hsw : ∀ j, Real.sqrt (w j) * Real.sqrt (w j) = w j := fun j => Real.mul_self_sqrt (hw j)
  have hdd : ∀ j k, 2 * dd (u i) (u j) (u k) =
      f 0 j * f 0 k - f 1 j * f 1 k - f 2 j * f 2 k - f 3 j * f 3 k := by
    intro j k
    have h1 : dd (u i) (u j) (u k) = Complex.normSq (α j * β k - α k * β j) := by
      rw [dd, hpq]
    rw [h1, normSq_two_by_two]
    simp [hf]
    ring
  have hD : ∀ j k, D j k = V 0 j * V 0 k - V 1 j * V 1 k - V 2 j * V 2 k - V 3 j * V 3 k := by
    intro j k
    simp only [hDdef, Matrix.of_apply, hV]
    rw [show 2 * (Real.sqrt (w j) * Real.sqrt (w k) * dd (u i) (u j) (u k)) =
      Real.sqrt (w j) * Real.sqrt (w k) * (2 * dd (u i) (u j) (u k)) by ring, hdd]
    ring
  have htr : ∑ j, D j j = 0 := by
    simp [hDdef, dd_self23]
  set v : Fin 8 → ℝ := fun j => if j = i then 0 else Real.sqrt (w j) with hv
  have key := spec_bound V D hD htr v
  have hDv : ∀ j, (D *ᵥ v) j = 2 * Real.sqrt (w j) * (1 - hh (u i) (u j)) := by
    intro j
    have hl := lagrange hT (u i) (u j)
    rw [hu i, hu j, one_mul] at hl
    rw [← hl, Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct, hDdef, Matrix.of_apply, hv]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp [dd_self13]
    · simp only [hk, if_false]
      linear_combination (2 * Real.sqrt (w j) * dd (u i) (u j) (u k)) * hsw k
  have hsumDv : ∑ j, (D *ᵥ v) j ^ 2 = 4 * (1 + ee w u i) := by
    have h1 := sum_w_hh hT (u i)
    rw [hu i] at h1
    have h3 := sum_w hT hu
    have e : ∑ j, (D *ᵥ v) j ^ 2 =
        4 * (∑ j, w j - 2 * ∑ j, w j * hh (u i) (u j) + ee w u i) := by
      simp only [hDv, ee, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (hw j)]; ring
    rw [e, h1, h3]; ring
  have hsumv : ∑ j, v j ^ 2 = 3 - w i := by
    have h3 := sum_w hT hu
    have e : ∀ j, v j ^ 2 = w j - (if j = i then w j else 0) := by
      intro j
      by_cases hj : j = i
      · simp [hv, hj]
      · simp only [hv, hj, if_false, sub_zero]
        rw [sq, hsw j]
    simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, h3]
  have hsumD : ∑ j, ∑ k, D j k ^ 2 = 4 * ∑ j, ∑ k, w j * w k * dd (u i) (u j) (u k) ^ 2 := by
    simp only [hDdef, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have := hsw j; have := hsw k
    rw [show (2 * (Real.sqrt (w j) * Real.sqrt (w k) * dd (u i) (u j) (u k))) ^ 2 =
      4 * ((Real.sqrt (w j) * Real.sqrt (w j)) * (Real.sqrt (w k) * Real.sqrt (w k)) *
        dd (u i) (u j) (u k) ^ 2) by ring, hsw j, hsw k]
  rw [hsumDv, hsumv, hsumD] at key
  linarith

theorem high_energy_lt (hw : ∀ i, 0 ≤ w i) (hT : WTight w u) (hu : ∀ i, nsq (u i) = 1)
    (hE : 17 / 10 ≤ EE w u) : 64 / 27 < Ycore w u := by
  set Ti : Fin 8 → ℝ := fun i => ∑ j, ∑ k, w j * w k * dd (u i) (u j) (u k) ^ 2 with hTi
  have hY : Ycore w u = ∑ i, w i * Ti i := by
    simp only [Ycore, hTi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ i, 4 / 3 * (w i * (1 + ee w u i) * (8 / 21 + 64 / 441 * (w i - (3 / 8)))) ≤
      w i * Ti i := by
    intro i
    have h1 := Ti_bound hw hT hu i
    have hw1 := w_le_one hw hT hu i
    have he0 := ee_ge_third hw hT hu i
    have hwi := hw i
    -- `(3 - w) τ(w) ≤ 1`
    have hτ : (3 - w i) * (8 / 21 + 64 / 441 * (w i - (3 / 8))) ≤ 1 := by
      nlinarith [sq_nonneg (w i - (3 / 8))]
    have hτ0 : 0 ≤ 8 / 21 + 64 / 441 * (w i - (3 / 8)) := by nlinarith
    have hT1 : 4 / 3 * (1 + ee w u i) * (8 / 21 + 64 / 441 * (w i - (3 / 8))) ≤ Ti i := by
      have h3 : 0 < 3 - w i := by linarith
      have : (3 - w i) * (4 / 3 * (1 + ee w u i) * (8 / 21 + 64 / 441 * (w i - (3 / 8)))) ≤
          (3 - w i) * Ti i := by
        nlinarith [mul_le_mul_of_nonneg_left hτ (by linarith : (0:ℝ) ≤ 4 / 3 * (1 + ee w u i))]
      exact le_of_mul_le_mul_left this h3
    nlinarith [mul_le_mul_of_nonneg_left hT1 hwi]
  have hsumT := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [← hY] at hsumT
  -- the weighted sum `∑ wᵢ sᵢ (1 + eᵢ) ≥ -3/128`
  have hw3 := sum_w hT hu
  have hpt : ∀ i, -((3 / 8) ^ 2 / 48) ≤
      (1 + ee w u i) * (w i - (3 / 8)) ^ 2 + (3 / 8) * (ee w u i - 2 / 3) * (w i - (3 / 8)) := by
    intro i
    have he0 := ee_ge_third hw hT hu i
    have he1 := ee_le_one hw hT hu i
    nlinarith [sq_nonneg (2 * (1 + ee w u i) * (w i - (3 / 8)) + (3 / 8) * (ee w u i - 2 / 3)),
      mul_nonneg (by linarith : (0:ℝ) ≤ ee w u i - 1 / 3) (by linarith : (0:ℝ) ≤ 13 - 12 * ee w u i)]
  have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, Nat.cast_ofNat] at hsum_pt
  have hEE : EE w u = ∑ i, w i * ee w u i := rfl
  have hpw : ∀ i, 4 / 3 * (w i * (1 + ee w u i) * (8 / 21 + 64 / 441 * (w i - (3 / 8)))) =
      4 / 3 * (8 / 21) * w i + 4 / 3 * (8 / 21) * (w i * ee w u i) +
      4 / 3 * (64 / 441) * ((1 + ee w u i) * (w i - (3 / 8)) ^ 2 + (3 / 8) * (ee w u i - 2 / 3) * (w i - (3 / 8))) +
      4 / 3 * (64 / 441) * (5 / 3 * (3 / 8)) * w i - 4 / 3 * (64 / 441) * (5 / 3 * (3 / 8)) * (3 / 8) := by
    intro i; ring
  simp only [hpw, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumT
  rw [← hEE, hw3] at hsumT
  linarith [hsumT, hsum_pt, hE]

theorem high_energy (hw : ∀ i, 0 ≤ w i) (hT : WTight w u) (hu : ∀ i, nsq (u i) = 1)
    (hE : 17 / 10 ≤ EE w u) : 64 / 27 ≤ Ycore w u :=
  (high_energy_lt hw hT hu hE).le

end SharpMoment38
