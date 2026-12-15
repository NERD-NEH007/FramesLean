module

public import SharpMoment38.Basic

/-!
# Balancing a Parseval frame

For a Parseval family `x₁, …, x₈ ∈ ℂ³` we minimise `S(L) = ∑ ‖L xᵢ‖⁴` over `det L = 1`.
At a minimiser the vectors `yᵢ = L xᵢ` satisfy `∑ ‖yᵢ‖² yᵢ yᵢ* = (S/3) I`, and `S ≥ 9/8`.
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset ComplexConjugate

/-- `‖v‖²` for `v ∈ ℂ³`. -/
noncomputable def nsq (v : Fin 3 → ℂ) : ℝ := ∑ a, Complex.normSq (v a)

/-- `x` is a Parseval family: `∑ᵢ xᵢ xᵢ* = I`. -/
def IsTight {n : ℕ} (x : Fin n → Fin 3 → ℂ) : Prop :=
  ∀ a c, ∑ i, x i a * star (x i c) = if a = c then 1 else 0

/-- The balancing functional `S(M) = ∑ ‖M xᵢ‖⁴`. -/
noncomputable def Sf {n : ℕ} (x : Fin n → Fin 3 → ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  ∑ i, nsq (M *ᵥ x i) ^ 2

lemma nsq_nonneg (v : Fin 3 → ℂ) : 0 ≤ nsq v :=
  Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _

lemma nsq_ofReal (v : Fin 3 → ℂ) : (nsq v : ℂ) = ∑ a, v a * conj (v a) := by
  simp [nsq, Complex.mul_conj]

lemma Sf_nonneg {n : ℕ} (x : Fin n → Fin 3 → ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    0 ≤ Sf x M :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

lemma isParseval_cols_iff {n : ℕ} (Φ : Matrix (Fin 3) (Fin n) ℂ) :
    IsParseval Φ ↔ IsTight (cols Φ) := by
  constructor
  · intro h a c
    have := congrFun (congrFun h a) c
    simpa [Matrix.mul_apply, cols, Matrix.one_apply] using this
  · intro h
    ext a c
    have := h a c
    simpa [Matrix.mul_apply, cols, Matrix.one_apply] using this

/-- Sum of `M xᵢ (M xᵢ)*` for a Parseval family: `∑ᵢ ‖M xᵢ‖² = ‖M‖_F²`. -/
lemma sum_nsq_mulVec {n : ℕ} {x : Fin n → Fin 3 → ℂ} (hx : IsTight x)
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ i, nsq (M *ᵥ x i) = ∑ a, ∑ b, Complex.normSq (M a b) := by
  apply Complex.ofReal_injective
  push_cast
  have hR : (∑ a, ∑ b, (Complex.normSq (M a b) : ℂ)) =
      ∑ a, ∑ b, ∑ b', M a b * conj (M a b') * (∑ i, x i b * star (x i b')) := by
    have hx' : ∀ a c, ∑ i, x i a * star (x i c) = if a = c then 1 else 0 := hx
    simp only [hx']
    simp [Complex.mul_conj]
  rw [hR]
  simp only [nsq_ofReal, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Finset.mul_sum,
    ← Finset.sum_add_distrib, map_add, map_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.star_def]
  ring

lemma sum_sq_le_eight {f : Fin 8 → ℝ} : (∑ i, f i) ^ 2 ≤ 8 * ∑ i, f i ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 8))) (f := f)
  simpa using this

lemma continuous_Sf {n : ℕ} (x : Fin n → Fin 3 → ℂ) : Continuous (Sf x) := by
  unfold Sf nsq
  refine continuous_finsetSum _ fun i _ => ?_
  refine Continuous.pow (continuous_finsetSum _ fun a _ => ?_) 2
  refine Complex.continuous_normSq.comp ?_
  exact (continuous_apply a).comp (Continuous.matrix_mulVec continuous_id continuous_const)

lemma exists_minimizer {x : Fin 8 → Fin 3 → ℂ} (hx : IsTight x) :
    ∃ L : Matrix (Fin 3) (Fin 3) ℂ, L.det = 1 ∧
      ∀ M : Matrix (Fin 3) (Fin 3) ℂ, M.det = 1 → Sf x L ≤ Sf x M := by
  set C : ℝ := 8 * Sf x 1 with hC
  set K : Set (Matrix (Fin 3) (Fin 3) ℂ) := {L | L.det = 1 ∧ Sf x L ≤ Sf x 1} with hK
  have hKclosed : IsClosed K :=
    (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const).inter
      (isClosed_le (continuous_Sf x) continuous_const)
  have hbound : ∀ L ∈ K, ∀ a b, ‖L a b‖ ≤ 1 + C := by
    intro L hL a b
    have hS : (∑ a, ∑ b, Complex.normSq (L a b)) ^ 2 ≤ C := by
      rw [← sum_nsq_mulVec hx L]
      calc (∑ i, nsq (L *ᵥ x i)) ^ 2 ≤ 8 * ∑ i, nsq (L *ᵥ x i) ^ 2 := sum_sq_le_eight
        _ ≤ C := by
          have h2 := hL.2
          rw [hC]; unfold Sf at h2 ⊢; linarith
    have h1 : Complex.normSq (L a b) ≤ ∑ a, ∑ b, Complex.normSq (L a b) := by
      have ha : Complex.normSq (L a b) ≤ ∑ b, Complex.normSq (L a b) :=
        Finset.single_le_sum (f := fun b => Complex.normSq (L a b))
          (fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ b)
      have hb : ∑ b, Complex.normSq (L a b) ≤ ∑ a, ∑ b, Complex.normSq (L a b) :=
        Finset.single_le_sum (f := fun a => ∑ b, Complex.normSq (L a b))
          (fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ a)
      linarith
    have ht : ‖L a b‖ ^ 2 = Complex.normSq (L a b) := Complex.sq_norm _
    have hnn : 0 ≤ ‖L a b‖ := norm_nonneg _
    have hT0 : 0 ≤ Complex.normSq (L a b) := Complex.normSq_nonneg _
    have h4 : ‖L a b‖ ^ 4 ≤ C := by
      have : ‖L a b‖ ^ 4 = (Complex.normSq (L a b)) ^ 2 := by rw [← ht]; ring
      rw [this]
      exact le_trans (pow_le_pow_left₀ hT0 h1 2) hS
    by_cases h : ‖L a b‖ ≤ 1
    · have : 0 ≤ C := le_trans (by positivity) h4
      linarith
    · push Not at h
      nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1) h.le 3]
  have hKsub : K ⊆ ((Set.univ.pi fun _ : Fin 3 => Set.univ.pi fun _ : Fin 3 =>
      Metric.closedBall (0 : ℂ) (1 + C)) : Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
    intro L hL
    show ∀ a ∈ (Set.univ : Set (Fin 3)), ∀ b ∈ (Set.univ : Set (Fin 3)),
      L a b ∈ Metric.closedBall (0 : ℂ) (1 + C)
    intro a _ b _
    rw [Metric.mem_closedBall, dist_zero_right]; exact hbound L hL a b
  have hKcpt : IsCompact K :=
    IsCompact.of_isClosed_subset
      (by exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _)
      hKclosed hKsub
  have h1K : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ K := ⟨Matrix.det_one, le_rfl⟩
  obtain ⟨L, hLK, hLmin⟩ :=
    hKcpt.exists_isMinOn ⟨1, h1K⟩ (continuous_Sf x).continuousOn
  refine ⟨L, hLK.1, fun M hM => ?_⟩
  by_cases hMS : Sf x M ≤ Sf x 1
  · exact hLmin ⟨hM, hMS⟩
  · push Not at hMS
    exact le_trans hLK.2 hMS.le

lemma Sf_smul {n : ℕ} (x : Fin n → Fin 3 → ℂ) (c : ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Sf x (c • M) = Complex.normSq c ^ 2 * Sf x M := by
  unfold Sf nsq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
    ← Finset.mul_sum]
  ring

lemma var_ineq {n : ℕ} {x : Fin n → Fin 3 → ℂ} {L : Matrix (Fin 3) (Fin 3) ℂ}
    (hL : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, M.det = 1 → Sf x L ≤ Sf x M)
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Sf x L ^ 3 * Complex.normSq M.det ^ 2 ≤ Sf x M ^ 3 := by
  by_cases h : M.det = 0
  · rw [h]; simp; exact pow_nonneg (Sf_nonneg x M) 3
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (M.det)⁻¹ (by norm_num : 0 < 3)
  have hdet : (c • M).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, hc, inv_mul_cancel₀ h]
  have h1 := hL _ hdet
  rw [Sf_smul] at h1
  have hc6 : Complex.normSq c ^ 6 * Complex.normSq M.det ^ 2 = 1 := by
    have : Complex.normSq c ^ 6 = Complex.normSq (c ^ 3) ^ 2 := by
      rw [map_pow]; ring
    rw [this, hc, Complex.normSq_inv, ← mul_pow, inv_mul_cancel₀]
    · norm_num
    · exact (Complex.normSq_pos.2 h).ne'
  have hS0 := Sf_nonneg x L
  have h3 : Sf x L ^ 3 ≤ (Complex.normSq c ^ 2 * Sf x M) ^ 3 := pow_le_pow_left₀ hS0 h1 3
  calc Sf x L ^ 3 * Complex.normSq M.det ^ 2
      ≤ (Complex.normSq c ^ 2 * Sf x M) ^ 3 * Complex.normSq M.det ^ 2 := by
        gcongr
    _ = (Complex.normSq c ^ 6 * Complex.normSq M.det ^ 2) * Sf x M ^ 3 := by ring
    _ = Sf x M ^ 3 := by rw [hc6, one_mul]

/-- If `c t + t² P(t) ≥ 0` for all real `t`, with `P` continuous, then `c = 0`. -/
lemma eq_zero_of_nonneg_poly {c : ℝ} {P : ℝ → ℝ} (hP : Continuous P)
    (h : ∀ t : ℝ, 0 ≤ c * t + t ^ 2 * P t) : c = 0 := by
  have hcont : Continuous fun t => c + t * P t := by fun_prop
  have hfac : ∀ t, c * t + t ^ 2 * P t = t * (c + t * P t) := fun t => by ring
  by_contra hc
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hev : ∀ᶠ t in nhds (0 : ℝ), c + t * P t < 0 := by
      have := hcont.tendsto 0
      simp only [zero_mul, add_zero] at this
      exact this.eventually (gt_mem_nhds hneg)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hmem : dist (ε / 2) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
    have h1 := hball hmem
    have h2 := h (ε / 2)
    rw [hfac] at h2
    nlinarith
  · have hev : ∀ᶠ t in nhds (0 : ℝ), 0 < c + t * P t := by
      have := hcont.tendsto 0
      simp only [zero_mul, add_zero] at this
      exact this.eventually (lt_mem_nhds hpos)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hmem : dist (-(ε / 2)) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith
    have h1 := hball hmem
    have h2 := h (-(ε / 2))
    rw [hfac] at h2
    nlinarith

lemma normSq_sub_smul (p q : ℂ) (t : ℝ) :
    Complex.normSq (p - (t : ℂ) * q) =
      Complex.normSq p - 2 * t * (p * conj q).re + t ^ 2 * Complex.normSq q := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

lemma det_one_sub_smul (H : Matrix (Fin 3) (Fin 3) ℂ) (htr : H 0 0 + H 1 1 + H 2 2 = 0)
    (t : ℂ) :
    (1 - t • H).det = 1 + t ^ 2 * ((H 0 0 * H 1 1 - H 0 1 * H 1 0 + H 0 0 * H 2 2 -
      H 0 2 * H 2 0 + H 1 1 * H 2 2 - H 1 2 * H 2 1) - t * H.det) := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  simp
  linear_combination (-t) * htr

lemma normSq_one_add (t : ℝ) (w : ℂ) :
    Complex.normSq (1 + (t : ℂ) ^ 2 * w) =
      1 + t ^ 2 * (2 * w.re + t ^ 2 * Complex.normSq w) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.one_re, Complex.one_im, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- The balanced configuration: a minimiser `L` gives `∑ ‖yᵢ‖² yᵢ yᵢ* = (S/3) I`. -/
theorem balanced_of_min {x : Fin 8 → Fin 3 → ℂ} (hx : IsTight x)
    {L : Matrix (Fin 3) (Fin 3) ℂ} (hdet : L.det = 1)
    (hL : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, M.det = 1 → Sf x L ≤ Sf x M) :
    ∀ a c, ∑ i, (nsq (L *ᵥ x i) : ℂ) * (L *ᵥ x i) a * conj ((L *ᵥ x i) c) =
      ((Sf x L / 3 : ℝ) : ℂ) * (if a = c then 1 else 0) := by
  set y : Fin 8 → Fin 3 → ℂ := fun i => L *ᵥ x i with hy
  set A : Fin 8 → ℝ := fun i => nsq (y i) with hA
  set S : ℝ := Sf x L with hS
  have hSA : S = ∑ i, A i ^ 2 := rfl
  set N : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun a c => ∑ i, (A i : ℂ) * y i a * conj (y i c) with hN
  set H : Matrix (Fin 3) (Fin 3) ℂ := N - ((S / 3 : ℝ) : ℂ) • 1 with hH
  -- trace of `H` vanishes
  have htrN : N 0 0 + N 1 1 + N 2 2 = (S : ℂ) := by
    simp only [hN, Matrix.of_apply, ← Finset.sum_add_distrib, hSA]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hA, nsq_ofReal, Fin.sum_univ_three]
    ring
  have htr : H 0 0 + H 1 1 + H 2 2 = 0 := by
    simp only [hH, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    push_cast
    linear_combination htrN
  have hHN : ∀ a c, N a c = H a c + ((S / 3 : ℝ) : ℂ) * (if a = c then 1 else 0) := by
    intro a c
    simp only [hH, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  -- the key quantity `∑ Aᵢ Bᵢ = ‖H‖²`
  set z : Fin 8 → Fin 3 → ℂ := fun i => H *ᵥ y i with hz
  set B : Fin 8 → ℝ := fun i => ∑ a, (y i a * conj (z i a)).re with hB
  set C : Fin 8 → ℝ := fun i => nsq (z i) with hCdef
  set nH : ℝ := ∑ a, ∑ c, Complex.normSq (H a c) with hnH
  have hAB : ∑ i, A i * B i = nH := by
    have hc : (∑ i, (A i : ℂ) * ∑ a, y i a * conj (z i a)) =
        ∑ a, ∑ c, conj (H a c) * N a c := by
      simp only [hN, hz, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Finset.mul_sum, ← Finset.sum_add_distrib, map_add, map_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hc2 : (∑ a, ∑ c, conj (H a c) * N a c) = (nH : ℂ) +
        ((S / 3 : ℝ) : ℂ) * conj (H 0 0 + H 1 1 + H 2 2) := by
      simp only [hHN, hnH, Fin.sum_univ_three]
      push_cast
      simp only [← Complex.mul_conj]
      simp
      ring
    rw [htr, map_zero, mul_zero, add_zero] at hc2
    have := congrArg Complex.re (hc.trans hc2)
    simp only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul] at this
    rw [← this]
  -- expansion of `S` along `M_t = (1 - t H) L`
  have hMt : ∀ t : ℝ, ∀ i, ((1 - (t : ℂ) • H) * L) *ᵥ x i = y i - (t : ℂ) • z i := by
    intro t i
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have hnsq : ∀ t : ℝ, ∀ i, nsq (y i - (t : ℂ) • z i) = A i - 2 * t * B i + t ^ 2 * C i := by
    intro t i
    simp only [nsq, hA, hB, hCdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      normSq_sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hSt : ∀ t : ℝ, Sf x ((1 - (t : ℂ) • H) * L) =
      S + t * ((-4) * nH + t * ∑ i, (4 * B i ^ 2 + 2 * A i * C i - 4 * t * B i * C i +
        t ^ 2 * C i ^ 2)) := by
    intro t
    simp only [Sf, hMt, hnsq, hSA, ← hAB, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  set e2 : ℂ := H 0 0 * H 1 1 - H 0 1 * H 1 0 + H 0 0 * H 2 2 - H 0 2 * H 2 0 +
      H 1 1 * H 2 2 - H 1 2 * H 2 1 with he2
  have hdett : ∀ t : ℝ, ((1 - (t : ℂ) • H) * L).det = 1 + (t : ℂ) ^ 2 * (e2 - t * H.det) := by
    intro t
    rw [Matrix.det_mul, hdet, mul_one, det_one_sub_smul H htr]
  -- the polynomial inequality
  set Q : ℝ → ℝ := fun t => ∑ i, (4 * B i ^ 2 + 2 * A i * C i - 4 * t * B i * C i +
      t ^ 2 * C i ^ 2) with hQ
  set V : ℝ → ℝ := fun t => (-4) * nH + t * Q t with hV
  set w : ℝ → ℂ := fun t => e2 - t * H.det with hw
  set ρ : ℝ → ℝ := fun t => 2 * (w t).re + t ^ 2 * Complex.normSq (w t) with hρ
  set P : ℝ → ℝ := fun t => 3 * S ^ 2 * Q t + 3 * S * V t ^ 2 + t * V t ^ 3 -
      S ^ 3 * (2 * ρ t + t ^ 2 * ρ t ^ 2) with hP
  have hPc : Continuous P := by
    simp only [hP, hV, hQ, hρ, hw]
    fun_prop
  have hpoly : ∀ t : ℝ, 0 ≤ (3 * S ^ 2 * (-4 * nH)) * t + t ^ 2 * P t := by
    intro t
    have h := var_ineq hL ((1 - (t : ℂ) • H) * L)
    rw [hSt t, hdett t] at h
    have hn : Complex.normSq (1 + (t : ℂ) ^ 2 * (e2 - t * H.det)) = 1 + t ^ 2 * ρ t := by
      simp only [hρ, hw]; exact normSq_one_add t _
    rw [hn] at h
    have : (S + t * ((-4) * nH + t * Q t)) ^ 3 - S ^ 3 * (1 + t ^ 2 * ρ t) ^ 2 =
        (3 * S ^ 2 * (-4 * nH)) * t + t ^ 2 * P t := by
      simp only [hP, hV]; ring
    rw [← this]
    simp only [hQ] at h ⊢
    linarith
  have hc0 := eq_zero_of_nonneg_poly hPc hpoly
  -- `S > 0`
  have hSpos : 0 < S := by
    by_contra hS0
    push Not at hS0
    have hS0' : S = 0 := le_antisymm hS0 (Sf_nonneg x L)
    have hAi : ∀ i, A i = 0 := by
      intro i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (A i))).1
        (hSA ▸ hS0') i (Finset.mem_univ i)
      exact pow_eq_zero_iff (by norm_num) |>.1 h
    have hsum := sum_nsq_mulVec hx L
    have h0 : ∑ a, ∑ b, Complex.normSq (L a b) = 0 := by
      rw [← hsum]; exact Finset.sum_eq_zero fun i _ => hAi i
    have hL0 : ∀ a b, L a b = 0 := by
      intro a b
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg
        fun b _ => Complex.normSq_nonneg (L a b))).1 h0 a (Finset.mem_univ a)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => Complex.normSq_nonneg (L a b))).1
        h1 b (Finset.mem_univ b)
      exact Complex.normSq_eq_zero.1 h2
    have : L.det = 0 := by
      rw [Matrix.det_fin_three]; simp [hL0]
    rw [hdet] at this; exact one_ne_zero this
  have hnH0 : nH = 0 := by
    have : 3 * S ^ 2 * (-4 * nH) = 0 := hc0
    have hS2 : S ^ 2 ≠ 0 := by positivity
    nlinarith [sq_nonneg S, mul_pos hSpos hSpos]
  have hH0 : ∀ a c, H a c = 0 := by
    intro a c
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg
      fun c _ => Complex.normSq_nonneg (H a c))).1 hnH0 a (Finset.mem_univ a)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => Complex.normSq_nonneg (H a c))).1
      h1 c (Finset.mem_univ c)
    exact Complex.normSq_eq_zero.1 h2
  intro a c
  have := hHN a c
  rw [hH0, zero_add] at this
  rw [← this, hN]
  rfl

open scoped ComplexOrder in
/-- `‖L‖_F² ≥ 3` when `det L = 1`. -/
lemma frob_ge_three {L : Matrix (Fin 3) (Fin 3) ℂ} (hdet : L.det = 1) :
    3 ≤ ∑ a, ∑ b, Complex.normSq (L a b) := by
  have hpsd : (L * Lᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose L
  set ev := hpsd.1.eigenvalues
  have hev0 : ∀ i, 0 ≤ ev i := fun i => hpsd.eigenvalues_nonneg i
  have hdetG : (L * Lᴴ).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, hdet, star_one, one_mul]
  have hprod : (∏ i, (ev i : ℂ)) = 1 := by
    rw [← hdetG, hpsd.1.det_eq_prod_eigenvalues]
    simp [ev]
  have htr : ((L * Lᴴ).trace : ℂ) = ∑ i, (ev i : ℂ) := by
    rw [hpsd.1.trace_eq_sum_eigenvalues]; simp [ev]
  have htr2 : (L * Lᴴ).trace = ((∑ a, ∑ b, Complex.normSq (L a b) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    push_cast
    simp [Complex.mul_conj]
  rw [htr2] at htr
  have hsum : (∑ a, ∑ b, Complex.normSq (L a b)) = ∑ i, ev i := by
    exact_mod_cast htr
  have hprod' : ∏ i, ev i = 1 := by exact_mod_cast hprod
  rw [Fin.prod_univ_three] at hprod'
  rw [hsum, Fin.sum_univ_three]
  have h0 := hev0 0; have h1 := hev0 1; have h2 := hev0 2
  nlinarith [sq_nonneg (ev 0 - ev 1), sq_nonneg (ev 1 - ev 2), sq_nonneg (ev 0 - ev 2),
    mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h0 h2,
    sq_nonneg (ev 0 + ev 1 + ev 2 - 3)]

lemma Sf_ge {x : Fin 8 → Fin 3 → ℂ} (hx : IsTight x) {L : Matrix (Fin 3) (Fin 3) ℂ}
    (hdet : L.det = 1) : 9 / 8 ≤ Sf x L := by
  have h3 := frob_ge_three hdet
  rw [← sum_nsq_mulVec hx L] at h3
  have hcs := sum_sq_le_eight (f := fun i => nsq (L *ᵥ x i))
  unfold Sf
  nlinarith

end SharpMoment38
