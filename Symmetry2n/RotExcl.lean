/-
Rotation exclusion at the Bloch level: a rotation of finite order `k ≥ 12` permuting the sites of
an optimal configuration is impossible. Conjugating by a Householder reflection puts its axis at
`e₃`; a suitable power is the rotation by `2π/k ≤ π/6`, and Section 4 applies.
-/
module

public import Symmetry2n.Section4
public import Symmetry2n.Axis
public import Symmetry2n.Lemma1
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

namespace Symmetry2n

open Matrix

/-- The hypotheses on the Bloch data of a maximizer. -/
structure OptHyp (n : ℕ) (a : Fin n → ℝ) (u : Fin n → V3) (m : ℝ) : Prop where
  hn : 3 ≤ n
  hm : 0 < m
  ha : ∀ i, 0 < a i
  hu : ∀ i, UnitV (u i)
  hinj : Function.Injective u
  hsum : ∑ i, a i = 2
  hcen : ∑ i, a i • u i = 0
  hrd : ∀ i j, i ≠ j → m ≤ rd a u i j
  hopt : IsBlochOptimal n m

/-- `rotZ` as a monoid homomorphism. -/
noncomputable def rotZHom : ℂ →* Matrix (Fin 3) (Fin 3) ℝ where
  toFun := rotZ
  map_one' := rotZ_one
  map_mul' z w := (rotZ_mul z w).symm

lemma orderOf_rotZ (z : ℂ) : orderOf (rotZ z) = orderOf z :=
  orderOf_injective rotZHom rotZ_injective z

lemma orth_transpose_mul {A : orthogonalGroup (Fin 3) ℝ} :
    (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * A = 1 := by
  have := (mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).1 A.2
  exact this

lemma perm_pow {n : ℕ} {u : Fin n → V3} {A : orthogonalGroup (Fin 3) ℝ}
    (hperm : ∀ i, ∃ j, u j = (A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u i) (l : ℕ) :
    ∀ i, ∃ j, u j = ((A ^ l : orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u i := by
  induction l with
  | zero => intro i; exact ⟨i, by simp⟩
  | succ l ih =>
    intro i
    obtain ⟨j, hj⟩ := hperm i
    obtain ⟨k, hk⟩ := ih j
    refine ⟨k, ?_⟩
    rw [pow_succ, UnitaryGroup.mul_val, ← mulVec_mulVec, ← hj, hk]

/-- The primitive root `exp(2πi/k)`. -/
lemma exp_props {k : ℕ} (hk : 12 ≤ k) :
    let ξ := Complex.exp (2 * Real.pi * Complex.I / k)
    Complex.normSq ξ = 1 ∧ √3 / 2 ≤ ξ.re ∧ 0 < ξ.im := by
  intro ξ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hξ : ξ = Complex.exp (((2 * Real.pi / k : ℝ) : ℂ) * Complex.I) := by
    simp only [ξ]; congr 1; push_cast; ring
  have hθ0 : 0 < 2 * Real.pi / k := by positivity
  have hθ1 : 2 * Real.pi / k ≤ Real.pi / 6 := by
    rw [div_le_div_iff₀ hk0 (by norm_num)]
    have : (12 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  refine ⟨?_, ?_, ?_⟩
  · rw [hξ, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  · rw [hξ, Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0.le (by linarith [Real.pi_pos]) hθ1
  · rw [hξ, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])

namespace OptHyp

variable {n : ℕ} {a : Fin n → ℝ} {u : Fin n → V3} {m : ℝ}

/-- **No rotation of order `≥ 12`.** -/
theorem orderOf_lt_twelve (H : OptHyp n a u m) (A : orthogonalGroup (Fin 3) ℝ)
    (hdet : (A : Matrix (Fin 3) (Fin 3) ℝ).det = 1)
    (hperm : ∀ i, ∃ j, u j = (A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u i) (hpos : 0 < orderOf A) :
    orderOf A < 12 := by
  by_contra hcon
  push_neg at hcon
  set k := orderOf A with hkdef
  obtain ⟨p, hp, hfix⟩ := exists_axis orth_transpose_mul hdet
  obtain ⟨z, hz1, hz⟩ := conj_eq_rotZ orth_transpose_mul hdet hp hfix
  -- the Householder reflection as an element of `O(3)`
  let Q : orthogonalGroup (Fin 3) ℝ := ⟨hh p, (mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).2 (hh_orth p)⟩
  have hQQ : Q * Q = 1 := Subtype.ext (by simp [Q, hh_mul_self])
  have hQinv : Q⁻¹ = Q := inv_eq_of_mul_eq_one_right hQQ
  -- orders
  have hconj : SemiconjBy Q A (Q * A * Q) := by
    unfold SemiconjBy; rw [mul_assoc (Q * A) Q Q, hQQ, mul_one]
  have hord1 : orderOf (Q * A * Q) = k := (hconj.orderOf_eq Q).symm
  have hcoe : ((Q * A * Q : orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = rotZ z := by
    simpa [Q] using hz
  have hordz : orderOf z = k := by
    rw [← orderOf_rotZ, ← hcoe, orderOf_submonoid, hord1]
  haveI : NeZero k := ⟨by omega⟩
  have hprim : IsPrimitiveRoot z k := hordz ▸ IsPrimitiveRoot.orderOf z
  set ξ := Complex.exp (2 * Real.pi * Complex.I / k) with hξdef
  have hξk : ξ ^ k = 1 := (Complex.isPrimitiveRoot_exp k (by omega)).pow_eq_one
  obtain ⟨l, -, hl⟩ := hprim.eq_pow_of_pow_eq_one hξk
  obtain ⟨hξ1, hξre, hξim⟩ := exp_props hcon
  -- the power `B = A ^ l` is conjugate to `rotZ ξ`
  set B := A ^ l with hBdef
  have hBconj : ((Q * B * Q : orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = rotZ ξ := by
    have : Q * B * Q = (Q * A * Q) ^ l := by
      rw [hBdef]; nth_rewrite 2 [← hQinv]; nth_rewrite 4 [← hQinv]; rw [conj_pow, hQinv]
    rw [this, SubmonoidClass.coe_pow, hcoe, rotZ_pow, hl]
  have hpermB := perm_pow hperm l
  choose σ hσ using hpermB
  have hBorth : (B : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * B = 1 := orth_transpose_mul
  have haσ := weights_invariant H.hn H.hm H.ha H.hu H.hinj H.hsum H.hcen H.hrd H.hopt hBorth
    (σ := σ) hσ
  -- the configuration in the new coordinates
  let u' : Fin n → V3 := fun i => hh p *ᵥ u i
  have hS : Sec4Hyp n a u' m ξ σ := by
    refine
      { hn := H.hn, hm := H.hm, ha := H.ha, hu := ?_, hinj := ?_, hsum := H.hsum, hcen := ?_,
        hrd := ?_, hopt := H.hopt, hω := hξ1, hre := hξre, him := hξim, hτ := ?_, haτ := haσ }
    · intro i; unfold UnitV; simp only [u']; rw [hh_dot]; exact H.hu i
    · intro i j h; exact H.hinj (hh_mulVec_injective p h)
    · simp only [u']
      have : ∑ i, a i • (hh p *ᵥ u i) = hh p *ᵥ ∑ i, a i • u i := by
        rw [mulVec_sum]; exact Finset.sum_congr rfl fun i _ => (mulVec_smul _ _ _).symm
      rw [this, H.hcen, mulVec_zero]
    · intro i j hij; unfold rd; simp only [u']; rw [hh_dot]; exact H.hrd i j hij
    · intro i
      simp only [u']
      rw [← hBconj, hσ i]
      simp only [Q, UnitaryGroup.mul_val, mulVec_mulVec]
      rw [Matrix.mul_assoc (hh p * (B : Matrix (Fin 3) (Fin 3) ℝ)) (hh p) (hh p), hh_mul_self,
        Matrix.mul_one]
  exact hS.false_of_sec4

end OptHyp

end Symmetry2n
