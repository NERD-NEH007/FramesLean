import BalanceLaw.Statement
import RectangularCB.Determinant
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
Proofs of the statements pinned in `BalanceLaw/Statement.lean`. Only the definitions of that file are used here,
never its placeholder theorems.

Route for the balance law. For a skew-Hermitian `K` the Cayley path `F (1 + tK) (1 - tK)⁻¹` stays in the Parseval set.
Along it the logarithm of the minor on `c` has derivative `4 Re tr (Π_c K)`. At a local maximizer no `K` raises
every tie, so by separation in the space of real functions on the column sets some tie-weighted average `M` of the
`Π_c` has `Re tr (M K) = 0` for every skew-Hermitian `K`. Hence `M` is Hermitian, and with `M P = M`, `P M = P` it is `P`.
-/
namespace BalanceLaw.Proof
open Matrix BalanceLaw
open scoped Topology

variable {𝕂 : Type*} [RCLike 𝕂] {r m n p : ℕ}

/-! ### W1: linear algebra of the oblique projections -/

theorem coord_apply (c : Fin r ↪o Fin n) (i : Fin n) (k : Fin r) :
    (1 : Matrix (Fin n) (Fin n) 𝕂).submatrix id c i k = if i = c k then 1 else 0 := Matrix.one_apply

theorem mul_coord (A : Matrix (Fin p) (Fin n) 𝕂) (c : Fin r ↪o Fin n) :
    A * (1 : Matrix (Fin n) (Fin n) 𝕂).submatrix id c = A.submatrix id c := by
  ext i j
  rw [Matrix.submatrix_apply]
  simp [Matrix.mul_apply, coord_apply, -Matrix.submatrix_apply]

theorem mul_oblique (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) (h : (F.submatrix id c).det ≠ 0) :
    F * oblique F c = F := by
  rw [oblique, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_coord,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), Matrix.one_mul]

theorem oblique_coord (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) (h : (F.submatrix id c).det ≠ 0) :
    oblique F c * (1 : Matrix (Fin n) (Fin n) 𝕂).submatrix id c = (1 : Matrix (Fin n) (Fin n) 𝕂).submatrix id c := by
  rw [oblique, Matrix.mul_assoc, mul_coord, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h), Matrix.mul_one]

theorem oblique_idempotent (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) (h : (F.submatrix id c).det ≠ 0) :
    oblique F c * oblique F c = oblique F c := by
  conv_lhs => lhs; rw [oblique]
  rw [Matrix.mul_assoc, mul_oblique F c h, ← oblique]

theorem oblique_apply_of_notMem (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) {i : Fin n}
    (hi : i ∉ Set.range c) (j : Fin n) : oblique F c i j = 0 := by
  rw [oblique, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [coord_apply, if_neg fun e => hi ⟨k, e.symm⟩, zero_mul]

theorem oblique_diag (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) (h : (F.submatrix id c).det ≠ 0)
    (i : Fin n) [Decidable (i ∈ Set.range c)] : oblique F c i i = if i ∈ Set.range c then 1 else 0 := by
  split_ifs with hi
  · obtain ⟨k, rfl⟩ := hi
    have := congrFun (congrFun (oblique_coord F c h) (c k)) k
    rw [mul_coord, coord_apply, if_pos rfl] at this
    exact this
  · exact oblique_apply_of_notMem F c hi i

theorem least_le (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) : least F ≤ minor F c :=
  ciInf_le (Set.finite_range _).bddBelow c

theorem det_ne_zero (F : Matrix (Fin r) (Fin n) 𝕂) (hp : 0 < least F) (c : Fin r ↪o Fin n) :
    (F.submatrix id c).det ≠ 0 := by
  intro h
  have := hp.trans_le (least_le F c)
  simp [minor, h] at this

theorem leverage_eq_weight (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hp : 0 < least F)
    (hb : Balanced F w) (i : Fin n) [DecidablePred fun c : Fin r ↪o Fin n => i ∈ Set.range c] :
    (Fᴴ * F) i i = ((∑ c ∈ Finset.univ.filter (fun c : Fin r ↪o Fin n => i ∈ Set.range c), w c : ℝ) : 𝕂) := by
  rw [← hb.2, average, Matrix.sum_apply, Finset.sum_filter, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.smul_apply, oblique_diag F c (det_ne_zero F hp c)]
  split_ifs <;> simp

theorem coord_compl (c : Fin r ↪o Fin n) (d : Fin m ↪o Fin n) (hcd : Set.range d = (Set.range c)ᶜ)
    (N : Matrix (Fin n) (Fin p) 𝕂) (hN : ∀ k j, N (c k) j = 0) :
    (1 : Matrix (Fin n) (Fin n) 𝕂).submatrix id d * N.submatrix d id = N := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ Set.range d
  · obtain ⟨k, rfl⟩ := hi
    rw [Finset.sum_eq_single k]
    · rw [coord_apply, if_pos rfl, one_mul, Matrix.submatrix_apply, id_eq]
    · intro b _ hb
      rw [coord_apply, if_neg fun e => hb (d.injective e).symm, zero_mul]
    · exact fun h => absurd (Finset.mem_univ k) h
  · have hc : i ∈ Set.range c := by
      by_contra h
      exact hi (hcd ▸ h)
    obtain ⟨k, rfl⟩ := hc
    rw [hN]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [coord_apply, if_neg fun e => hi ⟨b, e.symm⟩, zero_mul]

theorem oblique_compl (F : Matrix (Fin r) (Fin n) 𝕂) (G : Matrix (Fin m) (Fin n) 𝕂) (_hF : F * Fᴴ = 1)
    (_hG : G * Gᴴ = 1) (hFG : Fᴴ * F + Gᴴ * G = 1) (c : Fin r ↪o Fin n) (d : Fin m ↪o Fin n)
    (hcd : Set.range d = (Set.range c)ᶜ) (h : (F.submatrix id c).det ≠ 0) :
    (G.submatrix id d).det ≠ 0 ∧ oblique G d = (1 - oblique F c)ᴴ := by
  set N : Matrix (Fin n) (Fin n) 𝕂 := (1 - oblique F c)ᴴ with hN
  have hNF : N * Fᴴ = 0 := by
    rw [hN, ← Matrix.conjTranspose_mul, Matrix.mul_sub, mul_oblique F c h, Matrix.mul_one, sub_self,
      Matrix.conjTranspose_zero]
  have hNG : N * (Gᴴ * G) = N := by
    have := congrArg (N * ·) hFG
    simp only [Matrix.mul_add, Matrix.mul_one] at this
    rwa [← Matrix.mul_assoc, hNF, Matrix.zero_mul, zero_add] at this
  have hrow : ∀ k j, N (c k) j = 0 := by
    intro k j
    have e := congrFun (congrFun (oblique_coord F c h) j) k
    rw [mul_coord, coord_apply, Matrix.submatrix_apply, id_eq] at e
    rw [hN, Matrix.conjTranspose_apply, Matrix.sub_apply, e, Matrix.one_apply, sub_self, star_zero]
  have hEN := coord_compl c d hcd N hrow
  have hNGd : N.submatrix d id * (Gᴴ * G) = N.submatrix d id := by
    conv_rhs => rw [← hNG]
    rfl
  have hX : (N.submatrix d id * Gᴴ) * G.submatrix id d = 1 := by
    rw [← mul_coord G d, ← Matrix.mul_assoc, Matrix.mul_assoc (N.submatrix d id), mul_coord]
    rw [hNGd]
    ext a b
    have hd : d b ∉ Set.range c := by
      have : d b ∈ Set.range d := ⟨b, rfl⟩
      rw [hcd] at this
      exact this
    simp only [Matrix.submatrix_apply, id_eq, hN, Matrix.conjTranspose_apply, Matrix.sub_apply,
      oblique_apply_of_notMem F c hd, sub_zero, Matrix.one_apply, d.injective.eq_iff]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  have hdet : (G.submatrix id d).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hX
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  refine ⟨hdet, ?_⟩
  rw [oblique, Matrix.inv_eq_left_inv hX, Matrix.mul_assoc, Matrix.mul_assoc, hNGd, hEN]

/-! ### W2: Cauchy–Binet and the average over all column sets -/

theorem cols_bijective : Function.Bijective (RectangularCB.cols (k := r) (α := Fin n)) := by
  constructor
  · intro s t h
    apply Subtype.ext
    rw [← Finset.image_orderEmbOfFin_univ s.1 s.2, ← Finset.image_orderEmbOfFin_univ t.1 t.2]
    exact congrArg (fun f : Fin r ↪o Fin n => Finset.univ.image f) h
  · intro c
    refine ⟨⟨Finset.univ.map c.toEmbedding, by simp⟩, ?_⟩
    exact (Finset.orderEmbOfFin_unique' _ fun x => by simp).symm

theorem cauchyBinet (A B : Matrix (Fin r) (Fin n) 𝕂) :
    (A * Bᴴ).det = ∑ c : Fin r ↪o Fin n, (A.submatrix id c).det * star (B.submatrix id c).det := by
  rw [RectangularCB.det_mul]
  refine Fintype.sum_bijective _ cols_bijective _ _ fun s => ?_
  rw [← Matrix.det_conjTranspose]
  rfl

theorem minor_cast (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) :
    ((minor F c : ℝ) : 𝕂) = (F.submatrix id c).det * star (F.submatrix id c).det := by
  rw [minor, RCLike.star_def, RCLike.mul_conj]
  push_cast
  rfl

theorem sum_minor (F : Matrix (Fin r) (Fin n) 𝕂) (hF : F * Fᴴ = 1) : ∑ c, minor F c = 1 := by
  have h := cauchyBinet F F
  rw [hF, Matrix.det_one] at h
  have : ((∑ c, minor F c : ℝ) : 𝕂) = ((1 : ℝ) : 𝕂) := by
    rw [RCLike.ofReal_sum, RCLike.ofReal_one, h]
    exact Finset.sum_congr rfl fun c _ => minor_cast F c
  exact RCLike.ofReal_injective this

/-- Rank-one determinant update by an elementary matrix. -/
theorem det_one_add_mul_single (M : Matrix (Fin n) (Fin n) 𝕂) (i j : Fin n) :
    (1 + M * Matrix.single j i (1 : 𝕂)).det = 1 + M i j := by
  have : M * Matrix.single j i (1 : 𝕂) =
      replicateCol Unit (fun k => M k j) * replicateRow Unit (Pi.single i (1 : 𝕂)) := by
    ext a b
    by_cases hb : b = i
    · subst hb
      simp [Matrix.mul_apply, Matrix.single_apply]
    · simp [Matrix.mul_apply, hb, Ne.symm hb]
  rw [this, det_one_add_replicateCol_mul_replicateRow]
  simp

theorem average_all (F : Matrix (Fin r) (Fin n) 𝕂) (hF : F * Fᴴ = 1) :
    average F (minor F) = Fᴴ * F := by
  ext i j
  set S : Matrix (Fin n) (Fin n) 𝕂 := Matrix.single j i 1 with hS
  have hL : ((F + F * S) * Fᴴ).det = 1 + (Fᴴ * F) i j := by
    rw [Matrix.add_mul, hF, Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_assoc, det_one_add_mul_comm, hS,
      det_one_add_mul_single]
  have hR : ((F + F * S) * Fᴴ).det = ∑ c, (minor F c : 𝕂) * (1 + oblique F c i j) := by
    rw [cauchyBinet]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [minor_cast]
    by_cases h : (F.submatrix id c).det = 0
    · simp [h]
    have : (F + F * S).submatrix id c =
        F.submatrix id c * (1 + (F.submatrix id c)⁻¹ * F * S * (1 : Matrix (Fin n) (Fin n) 𝕂).submatrix id c) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), Matrix.one_mul, mul_coord]
      rfl
    rw [this, Matrix.det_mul, det_one_add_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← oblique, hS,
      det_one_add_mul_single]
    ring
  have h1 : (∑ c, (minor F c : 𝕂)) = 1 := by
    rw [← RCLike.ofReal_sum, sum_minor F hF, RCLike.ofReal_one]
  rw [hL] at hR
  simp only [mul_add, mul_one, Finset.sum_add_distrib, h1] at hR
  rw [average, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact (add_left_cancel hR).symm

/-! ### W3, step 1: a finite theorem of the alternative, by separation in the space `ι → ℝ` -/

/-- If no `x` makes every `L x i` with `i` in the set `T` positive, then a convex combination of the
functionals `L · i`, `i ∈ T`, vanishes. -/
theorem exists_weights {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] (T : ι → Prop)
    (L : E →ₗ[ℝ] (ι → ℝ)) (h : ∀ x, ∃ i, T i ∧ L x i ≤ 0) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, w i ≠ 0 → T i) ∧ ∀ x, ∑ i, w i * L x i = 0 := by
  classical
  set s : Set (ι → ℝ) := {y | ∀ i, T i → 0 < y i} with hs
  have hsc : Convex ℝ s := by
    intro x hx y hy a b ha hb hab i hi
    have hx := hx i hi
    have hy := hy i hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; simpa using hy
    · have := mul_pos ha hx
      have := mul_nonneg hb hy.le
      linarith
  have hso : IsOpen s := by
    simp only [hs, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (continuous_apply i)
  have hd : Disjoint s (LinearMap.range L : Set (ι → ℝ)) := by
    rw [Set.disjoint_left]
    rintro _ hy ⟨x, rfl⟩
    obtain ⟨i, hi, hx⟩ := h x
    exact absurd (hy i hi) (not_lt.2 hx)
  obtain ⟨f, u, hfs, hfu⟩ := geometric_hahn_banach_open hsc hso (LinearMap.range L).convex hd
  have hfu' : ∀ x, u ≤ f (L x) := fun x => hfu _ ⟨x, rfl⟩
  have hu : u ≤ 0 := by simpa using hfu' 0
  have hL : ∀ x, f (L x) = 0 := by
    intro x
    by_contra hne
    have h1 := hfu' (((u - 1) / f (L x)) • x)
    rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
    linarith
  set e : ι → ι → ℝ := fun i j => if i = j then 1 else 0 with he
  have hsum : ∀ y : ι → ℝ, f y = ∑ i, y i * f (e i) := fun y => by
    simpa using LinearMap.pi_apply_eq_sum_univ (f : (ι → ℝ) →ₗ[ℝ] ℝ) y
  have hneg : ∀ y, (∀ i, T i → 0 < y i) → f y < 0 := fun y hy => (hfs y hy).trans_le hu
  have h1 : f 1 < 0 := hneg 1 fun _ _ => one_pos
  have hline : ∀ i (k : ℝ), f (1 + k • e i) = f 1 + k * f (e i) := by
    intro i k
    rw [map_add, map_smul, smul_eq_mul]
  have hle : ∀ i, f (e i) ≤ 0 := by
    intro i
    by_contra hpos
    push Not at hpos
    have hk : 0 < -f 1 / f (e i) := div_pos (by linarith) hpos
    have := hneg (1 + (-f 1 / f (e i)) • e i) fun j _ => by
      have h0 : 0 ≤ (-f 1 / f (e i)) * e i j := mul_nonneg hk.le (by simp only [he]; split_ifs <;> norm_num)
      simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    rw [hline, div_mul_cancel₀ _ hpos.ne'] at this
    linarith
  have hT : ∀ i, f (e i) ≠ 0 → T i := by
    intro i hne
    by_contra hi
    have := hneg (1 + (-f 1 / f (e i)) • e i) fun j hj => by
      have : i ≠ j := fun h => hi (h ▸ hj)
      simp [he, this]
    rw [hline, div_mul_cancel₀ _ hne] at this
    linarith
  have hone : f 1 = ∑ i, f (e i) := by simpa using hsum 1
  refine ⟨fun i => f (e i) / f 1, fun i => div_nonneg_of_nonpos (hle i) h1.le, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div, ← hone, div_self h1.ne]
  · intro i hi
    exact hT i fun h0 => hi (by simp [h0])
  · intro x
    have := hsum (L x)
    rw [hL] at this
    calc ∑ i, f (e i) / f 1 * L x i = (∑ i, L x i * f (e i)) / f 1 := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [← this, zero_div]

/-! ### W3, step 2: derivative of the determinant at the identity -/

theorem hasDerivAt_det {A : ℝ → Matrix (Fin r) (Fin r) 𝕂} {A' : Matrix (Fin r) (Fin r) 𝕂}
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) 0) (h1 : A 0 = 1) :
    HasDerivAt (fun t => (A t).det) A'.trace 0 := by
  classical
  simp only [Matrix.det_apply']
  have key := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin r))))
    (fun σ _ => (HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin r)))
      (fun i _ => h (σ i) i)).const_mul ((Equiv.Perm.sign σ : ℤ) : 𝕂))
  suffices e : ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : 𝕂) *
      ∑ i, (∏ j ∈ Finset.univ.erase i, A 0 (σ j) j) • A' (σ i) i = A'.trace by
    rw [← e]
    exact key
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
  · simp [h1, Matrix.trace]
  · intro σ _ hσ
    rw [Finset.sum_eq_zero, mul_zero]
    intro i _
    have : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra hcon
      push Not at hcon
      apply hσ
      ext1 j
      by_cases hj : j = i
      · subst hj
        by_contra hne
        exact hne (σ.injective (hcon _ hne))
      · exact hcon j hj
    obtain ⟨j, hji, hj⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩), zero_smul]
    rw [h1, Matrix.one_apply_ne hj]
  · simp

/-- A function with positive derivative at `0` is larger than its value at `0` just to the right. -/
theorem eventually_gt_of_deriv_pos {φ : ℝ → ℝ} {a : ℝ} (h : HasDerivAt φ a 0) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), φ 0 < φ t := by
  have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 h).eventually (lt_mem_nhds ha)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (φ (0 + t) - φ 0) :=
    h1.filter_mono (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne')
  filter_upwards [h2, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [zero_add, smul_eq_mul] at ht
  have := (mul_pos_iff_of_pos_left (inv_pos.2 ht0)).1 ht
  linarith

/-! ### W3, step 3: the Cayley path -/

/-- `(1 + tK) (1 - tK)⁻¹`. -/
noncomputable def cayley (K : Matrix (Fin n) (Fin n) 𝕂) (t : ℝ) : Matrix (Fin n) (Fin n) 𝕂 :=
  (1 + t • K) * (1 - t • K)⁻¹

theorem cayley_zero (K : Matrix (Fin n) (Fin n) 𝕂) : cayley K 0 = 1 := by simp [cayley]

theorem continuous_lin (K : Matrix (Fin n) (Fin n) 𝕂) : Continuous fun t : ℝ => 1 - t • K :=
  continuous_const.sub (continuous_id.smul continuous_const)

theorem eventually_det_ne_zero (K : Matrix (Fin n) (Fin n) 𝕂) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (1 - t • K).det ≠ 0 := by
  have : ContinuousAt (fun t : ℝ => (1 - t • K).det) 0 := (continuous_lin K).matrix_det.continuousAt
  exact this.eventually_ne (by simp)

theorem continuousAt_resolvent (K : Matrix (Fin n) (Fin n) 𝕂) :
    ContinuousAt (fun t : ℝ => (1 - t • K)⁻¹) 0 := by
  have h : ContinuousAt Ring.inverse ((1 - (0 : ℝ) • K).det) := by
    have : ((1 : Matrix (Fin n) (Fin n) 𝕂) - (0 : ℝ) • K).det = 1 := by simp
    rw [this, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  exact ContinuousAt.comp (f := fun t : ℝ => 1 - t • K) (continuousAt_matrix_inv _ h)
    (continuous_lin K).continuousAt

theorem cayley_eventually_eq (K : Matrix (Fin n) (Fin n) 𝕂) :
    ∀ᶠ t in 𝓝 (0 : ℝ), cayley K t = 1 + t • ((2 : ℝ) • (K * (1 - t • K)⁻¹)) := by
  filter_upwards [eventually_det_ne_zero K] with t ht
  have hs : (1 + t • K) = (1 - t • K) + t • ((2 : ℝ) • K) := by
    rw [two_smul, smul_add]; abel
  rw [cayley, hs, Matrix.add_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ht), Matrix.smul_mul,
    Matrix.smul_mul]

theorem hasDerivAt_cayley (K : Matrix (Fin n) (Fin n) 𝕂) (i j : Fin n) :
    HasDerivAt (fun t => cayley K t i j) (((2 : ℝ) • K) i j) 0 := by
  set q : ℝ → 𝕂 := fun t => ((2 : ℝ) • (K * (1 - t • K)⁻¹)) i j with hq
  have hqc : ContinuousAt q 0 := by
    have h1 : ContinuousAt (fun t : ℝ => K * (1 - t • K)⁻¹) 0 :=
      (continuous_const.matrix_mul continuous_id).continuousAt.comp (continuousAt_resolvent K)
    have h2 := h1.const_smul (2 : ℝ)
    exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.comp h2
  have hq0 : q 0 = ((2 : ℝ) • K) i j := by simp [hq]
  have h1 : HasDerivAt (fun t : ℝ => (1 : Matrix (Fin n) (Fin n) 𝕂) i j + t • q t) (q 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine (hqc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp [smul_smul, inv_mul_cancel₀ ht]
  rw [← hq0]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [cayley_eventually_eq K] with t ht
  rw [ht, Matrix.add_apply, Matrix.smul_apply]

theorem continuousAt_cayley (K : Matrix (Fin n) (Fin n) 𝕂) : ContinuousAt (cayley K) 0 :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hasDerivAt_cayley K i j).continuousAt

theorem hasDerivAt_mul_mul {U : ℝ → Matrix (Fin n) (Fin n) 𝕂} {U' : Matrix (Fin n) (Fin n) 𝕂}
    (h : ∀ i j, HasDerivAt (fun t => U t i j) (U' i j) 0) (B : Matrix (Fin r) (Fin n) 𝕂)
    (C : Matrix (Fin n) (Fin p) 𝕂) (i : Fin r) (j : Fin p) :
    HasDerivAt (fun t => (B * U t * C) i j) ((B * U' * C) i j) 0 := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ =>
    (HasDerivAt.fun_sum fun l _ => (h l k).const_mul (B i l)).mul_const (C k j)

/-- First-order gain of the minor on `c` along the Cayley path. -/
theorem minor_gain (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) (h : (F.submatrix id c).det ≠ 0)
    (K : Matrix (Fin n) (Fin n) 𝕂) (hK : 0 < RCLike.re (oblique F c * K).trace) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), minor F c < minor (F * cayley K t) c := by
  set B := (F.submatrix id c)⁻¹ * F with hB
  set C := (1 : Matrix (Fin n) (Fin n) 𝕂).submatrix id c with hC
  have hBC : B * C = 1 := by
    rw [hB, hC, Matrix.mul_assoc, mul_coord, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h)]
  have hd : HasDerivAt (fun t => (B * cayley K t * C).det) (B * ((2 : ℝ) • K) * C).trace 0 :=
    hasDerivAt_det (hasDerivAt_mul_mul (hasDerivAt_cayley K) B C) (by rw [cayley_zero, Matrix.mul_one, hBC])
  have htr : RCLike.re (B * ((2 : ℝ) • K) * C).trace = 2 * RCLike.re (oblique F c * K).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.trace_smul, RCLike.smul_re, hB, hC,
      ← Matrix.mul_assoc, ← oblique]
  have hre : HasDerivAt (fun t => RCLike.re (B * cayley K t * C).det)
      (RCLike.re (B * ((2 : ℝ) • K) * C).trace) 0 :=
    (RCLike.reCLM (K := 𝕂)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hgt := eventually_gt_of_deriv_pos hre (by rw [htr]; linarith)
  filter_upwards [hgt] with t ht
  rw [cayley_zero, Matrix.mul_one, hBC, Matrix.det_one, RCLike.one_re] at ht
  have hn : 1 < ‖(B * cayley K t * C).det‖ := ht.trans_le (RCLike.re_le_norm _)
  have hfac : (F * cayley K t).submatrix id c = F.submatrix id c * (B * cayley K t * C) := by
    rw [hB, hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), Matrix.one_mul, mul_coord]
  have h0 : 0 < ‖(F.submatrix id c).det‖ := norm_pos_iff.2 h
  rw [minor, minor, hfac, Matrix.det_mul, norm_mul]
  exact pow_lt_pow_left₀ (lt_mul_of_one_lt_right h0 hn) h0.le two_ne_zero

theorem continuous_minor (c : Fin r ↪o Fin n) : Continuous fun F : Matrix (Fin r) (Fin n) 𝕂 => minor F c :=
  ((continuous_id.matrix_submatrix id c).matrix_det.norm).pow 2

theorem nonempty_of_least_pos (F : Matrix (Fin r) (Fin n) 𝕂) (hp : 0 < least F) : Nonempty (Fin r ↪o Fin n) := by
  by_contra h
  rw [not_nonempty_iff] at h
  rw [least, Real.iInf_of_isEmpty] at hp
  exact lt_irrefl _ hp

/-- At a local maximizer on `S`, no Cayley path that stays in `S` raises every tie to first order. -/
theorem exists_tie_nonpos {S : Set (Matrix (Fin r) (Fin n) 𝕂)} {F : Matrix (Fin r) (Fin n) 𝕂} (hp : 0 < least F)
    (hmax : IsLocalMaxOn least S F) (K : Matrix (Fin n) (Fin n) 𝕂)
    (hS : ∀ᶠ t in 𝓝 (0 : ℝ), F * cayley K t ∈ S) :
    ∃ c, minor F c = least F ∧ RCLike.re (oblique F c * K).trace ≤ 0 := by
  by_contra hcon
  push Not at hcon
  have : Nonempty (Fin r ↪o Fin n) := nonempty_of_least_pos F hp
  have hc : ContinuousAt (fun t => F * cayley K t) 0 :=
    (continuous_const.matrix_mul continuous_id).continuousAt.comp (continuousAt_cayley K)
  have hup : ∀ c, ∀ᶠ t in 𝓝[>] (0 : ℝ), least F < minor (F * cayley K t) c := by
    intro c
    by_cases htie : minor F c = least F
    · rw [← htie]
      exact minor_gain F c (det_ne_zero F hp c) K (hcon c htie)
    · have hlt : least F < minor F c := lt_of_le_of_ne (least_le F c) (Ne.symm htie)
      have hcm : ContinuousAt (fun t => minor (F * cayley K t) c) 0 :=
        (continuous_minor c).continuousAt.comp hc
      refine nhdsWithin_le_nhds (hcm.eventually (lt_mem_nhds ?_))
      simpa [cayley_zero] using hlt
  have ht : Filter.Tendsto (fun t => F * cayley K t) (𝓝[>] (0 : ℝ)) (𝓝[S] F) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, nhdsWithin_le_nhds hS⟩
    have := hc.tendsto
    simp only [cayley_zero, Matrix.mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, h1, h2⟩ := ((Filter.eventually_all.2 hup).and (ht.eventually hmax)).exists
  obtain ⟨c, hcmin⟩ := exists_eq_ciInf_of_finite (f := fun c => minor (F * cayley K t) c)
  have h3 := h1 c
  rw [hcmin] at h3
  exact absurd h2 (not_le.2 h3)

theorem cayley_unitary {K : Matrix (Fin n) (Fin n) 𝕂} (hK : Kᴴ = -K) {t : ℝ} (ht : (1 - t • K).det ≠ 0) :
    cayley K t * (cayley K t)ᴴ = 1 := by
  have e1 : (1 + t • K)ᴴ = 1 - t • K := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hK, star_trivial,
      smul_neg, sub_eq_add_neg]
  have e2 : (1 - t • K)ᴴ = 1 + t • K := by rw [← e1, Matrix.conjTranspose_conjTranspose]
  have hcomm : (1 + t • K) * (1 - t • K) = (1 - t • K) * (1 + t • K) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have hu := isUnit_iff_ne_zero.2 ht
  have hu' : IsUnit (1 + t • K).det := by
    rw [← e2, Matrix.det_conjTranspose]
    exact isUnit_iff_ne_zero.2 (star_ne_zero.2 ht)
  rw [cayley, Matrix.conjTranspose_mul, e1, Matrix.conjTranspose_nonsing_inv, e2]
  calc (1 + t • K) * (1 - t • K)⁻¹ * ((1 + t • K)⁻¹ * (1 - t • K))
      = (1 + t • K) * ((1 - t • K)⁻¹ * (1 + t • K)⁻¹) * (1 - t • K) := by simp only [Matrix.mul_assoc]
    _ = (1 + t • K) * ((1 + t • K)⁻¹ * (1 - t • K)⁻¹) * (1 - t • K) := by
        rw [← Matrix.mul_inv_rev, hcomm, Matrix.mul_inv_rev]
    _ = 1 := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu', Matrix.one_mul, Matrix.nonsing_inv_mul _ hu]

theorem mul_cayley_mem_parseval {F : Matrix (Fin r) (Fin n) 𝕂} (hF : F * Fᴴ = 1)
    {K : Matrix (Fin n) (Fin n) 𝕂} (hK : Kᴴ = -K) {t : ℝ} (ht : (1 - t • K).det ≠ 0) :
    F * cayley K t * (F * cayley K t)ᴴ = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cayley K t), cayley_unitary hK ht,
    Matrix.one_mul, hF]

/-! ### W3, step 4: from the paths to weights, and from weights to the projection -/

theorem average_mul (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (X : Matrix (Fin n) (Fin n) 𝕂) :
    average F w * X = ∑ c, (w c : 𝕂) • (oblique F c * X) := by
  rw [average, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => Matrix.smul_mul _ _ _

theorem re_trace_average_mul (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ)
    (X : Matrix (Fin n) (Fin n) 𝕂) :
    RCLike.re (average F w * X).trace = ∑ c, w c * RCLike.re (oblique F c * X).trace := by
  rw [average_mul, Matrix.trace_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul, RCLike.re_ofReal_mul]

/-- Tie weights whose average is orthogonal to every admissible direction `Φ X`. -/
theorem exists_tieWeight (F : Matrix (Fin r) (Fin n) 𝕂)
    (Φ : Matrix (Fin n) (Fin n) 𝕂 →ₗ[ℝ] Matrix (Fin n) (Fin n) 𝕂)
    (h : ∀ X, ∃ c, minor F c = least F ∧ RCLike.re (oblique F c * Φ X).trace ≤ 0) :
    ∃ w, IsTieWeight F w ∧ ∀ X, RCLike.re (average F w * Φ X).trace = 0 := by
  let L : Matrix (Fin n) (Fin n) 𝕂 →ₗ[ℝ] ((Fin r ↪o Fin n) → ℝ) :=
    { toFun := fun X c => RCLike.re (oblique F c * Φ X).trace
      map_add' := fun X Y => by
        ext c
        simp [Matrix.mul_add]
      map_smul' := fun a X => by
        ext c
        simp [Matrix.trace_smul, RCLike.smul_re] }
  obtain ⟨w, h0, h1, h2, h3⟩ := exists_weights (fun c => minor F c = least F) L h
  exact ⟨w, ⟨h0, h1, h2⟩, fun X => by rw [re_trace_average_mul]; exact h3 X⟩

theorem eq_zero_of_re_trace {D : Matrix (Fin n) (Fin n) 𝕂} (h : RCLike.re (D * Dᴴ).trace = 0) : D = 0 := by
  have e : RCLike.re (D * Dᴴ).trace = ∑ i, ∑ j, ‖D i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [e] at h
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _).1 h i
    (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h1 j (Finset.mem_univ j)
  simpa using h2

/-- A matrix orthogonal to every skew-Hermitian matrix is Hermitian. -/
theorem hermitian_of_re_trace {M : Matrix (Fin n) (Fin n) 𝕂}
    (h : ∀ X : Matrix (Fin n) (Fin n) 𝕂, RCLike.re (M * (X - Xᴴ)).trace = 0) : Mᴴ = M := by
  have h1 := h Mᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.trace_sub, map_sub] at h1
  have h2 : RCLike.re (Mᴴ * Mᴴ).trace = RCLike.re (M * M).trace := by
    rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, RCLike.star_def, RCLike.conj_re]
  have h3 : M - Mᴴ = 0 := by
    apply eq_zero_of_re_trace
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, map_sub, map_sub, map_sub, h2,
      Matrix.trace_mul_comm Mᴴ M]
    linarith
  exact (sub_eq_zero.1 h3).symm

theorem average_mul_proj (F : Matrix (Fin r) (Fin n) 𝕂) (hF : F * Fᴴ = 1) (w : (Fin r ↪o Fin n) → ℝ) :
    average F w * (Fᴴ * F) = average F w := by
  rw [average_mul, average]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [oblique, Matrix.mul_assoc _ F, ← Matrix.mul_assoc F, hF, Matrix.one_mul]

theorem mul_average (F : Matrix (Fin r) (Fin n) 𝕂) (hp : 0 < least F) (w : (Fin r ↪o Fin n) → ℝ)
    (hw : ∑ c, w c = 1) : F * average F w = F := by
  rw [average, Matrix.mul_sum]
  have : ∀ c, F * ((w c : 𝕂) • oblique F c) = (w c : 𝕂) • F := fun c => by
    rw [Matrix.mul_smul, mul_oblique F c (det_ne_zero F hp c)]
  rw [Finset.sum_congr rfl fun c _ => this c, ← Finset.sum_smul, ← RCLike.ofReal_sum, hw, RCLike.ofReal_one,
    one_smul]

/-- `X ↦ X - Xᴴ`, real-linear. -/
noncomputable def skew : Matrix (Fin n) (Fin n) 𝕂 →ₗ[ℝ] Matrix (Fin n) (Fin n) 𝕂 where
  toFun X := X - Xᴴ
  map_add' X Y := by rw [Matrix.conjTranspose_add]; abel
  map_smul' a X := by rw [Matrix.conjTranspose_smul, star_trivial, RingHom.id_apply, smul_sub]

theorem skew_conj (X : Matrix (Fin n) (Fin n) 𝕂) : (skew X)ᴴ = -skew X := by
  change (X - Xᴴ)ᴴ = -(X - Xᴴ)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, neg_sub]

theorem exists_balanced_of_isLocalMaxOn (F : Matrix (Fin r) (Fin n) 𝕂) (hF : F ∈ parseval 𝕂 r n)
    (hp : 0 < least F) (hmax : IsLocalMaxOn least (parseval 𝕂 r n) F) : ∃ w, Balanced F w := by
  have hF' : F * Fᴴ = 1 := hF
  obtain ⟨w, hw, hort⟩ := exists_tieWeight F skew fun X => exists_tie_nonpos hp hmax (skew X) (by
    filter_upwards [eventually_det_ne_zero (skew X)] with t ht
    exact mul_cayley_mem_parseval hF' (skew_conj X) ht)
  refine ⟨w, hw, ?_⟩
  have hM : (average F w)ᴴ = average F w := hermitian_of_re_trace hort
  calc average F w = (average F w)ᴴ := hM.symm
    _ = (average F w * (Fᴴ * F))ᴴ := by rw [average_mul_proj F hF']
    _ = Fᴴ * F * average F w := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM]
    _ = Fᴴ * F := by rw [Matrix.mul_assoc, mul_average F hp w hw.2.1]

/-! ### W4: the closed slice -/

/-- Averaging over the coordinates: the orthogonal projection onto the constants. -/
noncomputable def mean (𝕂 : Type*) [RCLike 𝕂] (n : ℕ) : Matrix (Fin n) (Fin n) 𝕂 := Matrix.of fun _ _ => (n : 𝕂)⁻¹

theorem mean_mulVec (v : Fin n → 𝕂) : mean 𝕂 n *ᵥ v = ((n : 𝕂)⁻¹ * ∑ i, v i) • (1 : Fin n → 𝕂) := by
  ext i
  simp [mean, Matrix.mulVec, dotProduct, Finset.mul_sum]

theorem mean_conj : (mean 𝕂 n)ᴴ = mean 𝕂 n := by
  ext i j
  simp [mean]

/-- The orthogonal projection onto the sum-zero vectors. -/
noncomputable def cen (𝕂 : Type*) [RCLike 𝕂] (n : ℕ) : Matrix (Fin n) (Fin n) 𝕂 := 1 - mean 𝕂 n

theorem cen_conj : (cen 𝕂 n)ᴴ = cen 𝕂 n := by
  rw [cen, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, mean_conj]

theorem cen_mulVec (v : Fin n → 𝕂) :
    cen 𝕂 n *ᵥ v = v - ((n : 𝕂)⁻¹ * ∑ i, v i) • (1 : Fin n → 𝕂) := by
  rw [cen, Matrix.sub_mulVec, Matrix.one_mulVec, mean_mulVec]

theorem cen_one : cen 𝕂 n *ᵥ (1 : Fin n → 𝕂) = 0 := by
  rw [cen_mulVec]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · have : (n : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    simp [this]

theorem mul_mean {P : Matrix (Fin n) (Fin n) 𝕂} (h : P *ᵥ 1 = 1) : P * mean 𝕂 n = mean 𝕂 n := by
  ext i j
  have := congrFun h i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at this
  simp [Matrix.mul_apply, mean, ← Finset.sum_mul, this]

theorem cen_comm {P : Matrix (Fin n) (Fin n) 𝕂} (hP : Pᴴ = P) (h : P *ᵥ 1 = 1) :
    cen 𝕂 n * P = P * cen 𝕂 n := by
  have h1 := mul_mean h
  have h2 : mean 𝕂 n * P = mean 𝕂 n := by
    have := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, hP, mean_conj] at this
  rw [cen, Matrix.sub_mul, Matrix.mul_sub, h1, h2, Matrix.one_mul, Matrix.mul_one]

theorem cayley_mulVec_one {K : Matrix (Fin n) (Fin n) 𝕂} (hK : K *ᵥ 1 = 0) {t : ℝ} (ht : (1 - t • K).det ≠ 0) :
    cayley K t *ᵥ 1 = 1 := by
  have h1 : (1 - t • K) *ᵥ (1 : Fin n → 𝕂) = 1 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hK, smul_zero, sub_zero]
  have h2 : (1 - t • K)⁻¹ *ᵥ (1 : Fin n → 𝕂) = 1 := by
    conv_lhs => rw [← h1]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 ht), Matrix.one_mulVec]
  rw [cayley, ← Matrix.mulVec_mulVec, h2, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hK,
    smul_zero, add_zero]

theorem mul_cayley_mem_closed {F : Matrix (Fin r) (Fin n) 𝕂} (hF : F ∈ closedParseval 𝕂 r n)
    {K : Matrix (Fin n) (Fin n) 𝕂} (hK : Kᴴ = -K) (hK1 : K *ᵥ 1 = 0) {t : ℝ} (ht : (1 - t • K).det ≠ 0) :
    F * cayley K t ∈ closedParseval 𝕂 r n := by
  refine ⟨mul_cayley_mem_parseval hF.1 hK ht, ?_⟩
  have hU := mul_eq_one_comm.1 (cayley_unitary hK ht)
  have h1 := cayley_mulVec_one hK1 ht
  have h2 : (cayley K t)ᴴ *ᵥ (1 : Fin n → 𝕂) = 1 := by
    conv_lhs => rw [← h1]
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have : (F * cayley K t)ᴴ * (F * cayley K t) = (cayley K t)ᴴ * ((Fᴴ * F) * cayley K t) := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [this, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, hF.2, h2]

/-- `X ↦ Q (X - Xᴴ) Q` with `Q` the projection onto the sum-zero vectors, real-linear. -/
noncomputable def skewCen : Matrix (Fin n) (Fin n) 𝕂 →ₗ[ℝ] Matrix (Fin n) (Fin n) 𝕂 where
  toFun X := cen 𝕂 n * skew X * cen 𝕂 n
  map_add' X Y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' a X := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem exists_closed_balance (F : Matrix (Fin r) (Fin n) 𝕂) (hF : F ∈ closedParseval 𝕂 r n)
    (hp : 0 < least F) (hmax : IsLocalMaxOn least (closedParseval 𝕂 r n) F) :
    ∃ w, IsTieWeight F w ∧ ∀ v : Fin n → 𝕂, (Fᴴ * F) *ᵥ v = v → ∑ i, v i = 0 → average F w *ᵥ v = v := by
  obtain ⟨w, hw, hort⟩ := exists_tieWeight F skewCen fun X => exists_tie_nonpos hp hmax (skewCen X) (by
    have hsk : (skewCen X)ᴴ = -skewCen X := by
      change (cen 𝕂 n * skew X * cen 𝕂 n)ᴴ = -(cen 𝕂 n * skew X * cen 𝕂 n)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, cen_conj, skew_conj, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc]
    have h1 : skewCen X *ᵥ (1 : Fin n → 𝕂) = 0 := by
      change (cen 𝕂 n * skew X * cen 𝕂 n) *ᵥ (1 : Fin n → 𝕂) = 0
      rw [← Matrix.mulVec_mulVec, cen_one, Matrix.mulVec_zero]
    filter_upwards [eventually_det_ne_zero (skewCen X)] with t ht
    exact mul_cayley_mem_closed hF hsk h1 ht)
  refine ⟨w, hw, fun v hv hv0 => ?_⟩
  set M := average F w with hM
  set P := Fᴴ * F with hP
  set Q := cen 𝕂 n with hQ
  have hPc : Pᴴ = P := by rw [hP, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hP1 : P *ᵥ 1 = 1 := hF.2
  have hcomm : Q * P = P * Q := cen_comm hPc hP1
  have hMP : M * P = M := average_mul_proj F hF.1 w
  have hPM : P * M = P := by rw [hP, Matrix.mul_assoc, mul_average F hp w hw.2.1]
  have hN : (Q * M * Q)ᴴ = Q * M * Q := by
    apply hermitian_of_re_trace
    intro X
    have h := hort X
    change RCLike.re (M * (Q * (X - Xᴴ) * Q)).trace = 0 at h
    rw [← h, ← Matrix.mul_assoc M, Matrix.trace_mul_comm _ Q]
    simp only [Matrix.mul_assoc]
  have hNP : Q * M * Q * P = Q * M * Q := by
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, Matrix.mul_assoc Q M P, hMP]
  have hPN : P * (Q * M * Q) = Q * P * Q := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc Q P M, hPM]
  have hNe : Q * M * Q = Q * P * Q := by
    calc Q * M * Q = (Q * M * Q * P)ᴴ := by rw [hNP, hN]
      _ = P * (Q * M * Q) := by rw [Matrix.conjTranspose_mul, hPc, hN]
      _ = Q * P * Q := hPN
  have hQv : Q *ᵥ v = v := by rw [hQ, cen_mulVec, hv0, mul_zero, zero_smul, sub_zero]
  have h1 : Q *ᵥ (M *ᵥ v) = v := by
    have := congrArg (· *ᵥ v) hNe
    simp only [← Matrix.mulVec_mulVec, hQv, hv] at this
    exact this
  rw [hQ, cen_mulVec, sub_eq_iff_eq_add] at h1
  set a := (n : 𝕂)⁻¹ * ∑ i, (M *ᵥ v) i with ha
  have h2 : a • (1 : Fin n → 𝕂) = 0 := by
    have := congrArg (P *ᵥ ·) h1
    simp only [Matrix.mulVec_mulVec, hPM, Matrix.mulVec_add, Matrix.mulVec_smul, hv, hP1] at this
    exact left_eq_add.1 this
  rw [h1, h2, add_zero]

end BalanceLaw.Proof
