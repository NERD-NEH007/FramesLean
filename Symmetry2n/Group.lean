/-
The symmetry group `G` of a maximizer: it is a subgroup of `O(3)`, each element permutes the
sites, determinants are `±1`, and `G` is finite (an element is determined by the permutation
it induces and by its determinant).
-/
module

public import Symmetry2n.RotExcl
public import Symmetry2n.Optimal
public import Symmetry2n.Statement

@[expose] public section

namespace Symmetry2n

open Matrix

variable {n : ℕ}

local notation "O3" => orthogonalGroup (Fin 3) ℝ

/-- The symmetry set as a subgroup of `O(3)`. -/
def symSubgroup (F : Matrix (Fin 2) (Fin n) ℂ) : Subgroup O3 where
  carrier := symmetrySet F
  one_mem' := by simp [symmetrySet]
  mul_mem' := by
    intro A B hA hB
    simp only [symmetrySet, Set.mem_setOf_eq] at *
    rw [show (fun x => ((A * B : O3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) =
      (fun x => (A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) ∘ (fun x => (B : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x)
      by ext1 x; simp [mulVec_mulVec], Set.image_comp, hB, hA]
  inv_mem' := by
    intro A hA
    simp only [symmetrySet, Set.mem_setOf_eq] at *
    have hcomp : (fun x => ((A⁻¹ : O3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) ∘
        (fun x => (A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) = id := by
      ext1 x
      simp only [Function.comp, mulVec_mulVec, id]
      rw [← UnitaryGroup.mul_val, inv_mul_cancel, UnitaryGroup.one_val, one_mulVec]
    conv_lhs => rw [← hA]
    rw [← Set.image_comp, hcomp, Set.image_id]

lemma mem_symSubgroup {F : Matrix (Fin 2) (Fin n) ℂ} {A : O3} :
    A ∈ symSubgroup F ↔ A ∈ symmetrySet F := Iff.rfl

lemma det_orth (A : O3) : (A : Matrix (Fin 3) (Fin 3) ℝ).det = 1 ∨
    (A : Matrix (Fin 3) (Fin 3) ℝ).det = -1 := by
  have h := congrArg Matrix.det (orth_transpose_mul (A := A))
  rw [det_mul, det_transpose, det_one] at h
  have : ((A : Matrix (Fin 3) (Fin 3) ℝ).det - 1) * ((A : Matrix (Fin 3) (Fin 3) ℝ).det + 1) = 0 := by
    ring_nf; linarith
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

/-- An element of `G` maps every site to a site. -/
lemma perm_of_mem {F : Matrix (Fin 2) (Fin n) ℂ} (hcol : ∀ i, (fun r => F r i) ≠ 0) {A : O3}
    (hA : A ∈ symmetrySet F) : ∀ i, ∃ j, fu F j = (A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ fu F i := by
  intro i
  have h1 : (A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ fu F i ∈ blochSet F := by
    rw [← hA]; exact ⟨fu F i, by rw [blochSet_eq_range hcol]; exact ⟨i, rfl⟩, rfl⟩
  rw [blochSet_eq_range hcol] at h1
  obtain ⟨j, hj⟩ := h1
  exact ⟨j, hj⟩

/-- A rotation fixing three distinct unit vectors is the identity. -/
theorem rot_fix_eq_one {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : Cᵀ * C = 1) (hdet : C.det = 1)
    {v0 v1 v2 : V3} (h0 : UnitV v0) (h1 : UnitV v1) (h2 : UnitV v2) (h01 : v0 ≠ v1)
    (h02 : v0 ≠ v2) (h12 : v1 ≠ v2) (f0 : C *ᵥ v0 = v0) (f1 : C *ᵥ v1 = v1)
    (f2 : C *ᵥ v2 = v2) : C = 1 := by
  obtain ⟨z, hz, hcz⟩ := conj_eq_rotZ hC hdet h0 f0
  set p := v0
  have hfix : ∀ v, C *ᵥ v = v → rotZ z *ᵥ (hh p *ᵥ v) = hh p *ᵥ v := by
    intro v hv
    rw [← hcz, mulVec_mulVec, Matrix.mul_assoc, hh_mul_self, Matrix.mul_one, ← mulVec_mulVec, hv]
  have hunit : ∀ v, UnitV v → UnitV (hh p *ᵥ v) := by
    intro v hv; unfold UnitV; rw [hh_dot]; exact hv
  by_contra hne
  have hz1 : z ≠ 1 := by
    intro h; apply hne
    rw [h, rotZ_one] at hcz
    calc C = hh p * (hh p * C * hh p) * hh p := by
          simp only [← Matrix.mul_assoc, hh_mul_self, Matrix.one_mul]
          rw [Matrix.mul_assoc, hh_mul_self, Matrix.mul_one]
      _ = 1 := by rw [hcz, Matrix.mul_one, hh_mul_self]
  -- every vector fixed by `rotZ z` is polar
  have hpolar : ∀ w : V3, UnitV w → rotZ z *ᵥ w = w → w 2 = 1 ∨ w 2 = -1 := by
    intro w hw hfw
    by_cases him : z.im = 0
    · -- `z = -1`
      have hre : z.re = -1 := by
        rw [Complex.normSq_apply, him] at hz
        have : (z.re - 1) * (z.re + 1) = 0 := by ring_nf; linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (Complex.ext (by simp; linarith) (by simp [him])) hz1
        · linarith
      rw [rotZ_mulVec, hre, him] at hfw
      have e0 := congrFun hfw 0
      have e1 := congrFun hfw 1
      simp at e0 e1
      have hw0 : w 0 = 0 := by linarith
      have hw1 : w 1 = 0 := by linarith
      rw [unitV_iff, hw0, hw1] at hw
      have : (w 2 - 1) * (w 2 + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    · have := fix_rotZ_polar him hw hfw
      exact not_nonpolar hw this
  have q0 := hpolar _ (hunit _ h0) (hfix _ f0)
  have q1 := hpolar _ (hunit _ h1) (hfix _ f1)
  have q2 := hpolar _ (hunit _ h2) (hfix _ f2)
  have inj := hh_mulVec_injective p
  have e1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have e2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have eqv : ∀ {x y : V3}, UnitV x → UnitV y → ∀ {ε : ℝ}, ε ^ 2 = 1 →
      (hh p *ᵥ x) 2 = ε → (hh p *ᵥ y) 2 = ε → x = y := fun hx hy _ hε a b =>
    inj (polar_eq (hunit _ hx) (hunit _ hy) hε a b)
  rcases q0 with a0 | a0 <;> rcases q1 with a1 | a1 <;> rcases q2 with a2 | a2
  · exact h01 (eqv h0 h1 e1 a0 a1)
  · exact h01 (eqv h0 h1 e1 a0 a1)
  · exact h02 (eqv h0 h2 e1 a0 a2)
  · exact h12 (eqv h1 h2 e2 a1 a2)
  · exact h12 (eqv h1 h2 e1 a1 a2)
  · exact h02 (eqv h0 h2 e2 a0 a2)
  · exact h01 (eqv h0 h1 e2 a0 a1)
  · exact h01 (eqv h0 h1 e2 a0 a1)

/-- The symmetry group of a maximizer is finite. -/
theorem finite_symSubgroup (hn : 3 ≤ n) {F : Matrix (Fin 2) (Fin n) ℂ} (D : MaxData n F) :
    Finite (symSubgroup F) := by
  classical
  have hperm : ∀ A : symSubgroup F, ∀ i, ∃ j, fu F j = ((A : O3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ fu F i :=
    fun A => perm_of_mem D.hcol A.2
  choose σ hσ using hperm
  let f : symSubgroup F → (Fin n → Fin n) × Bool := fun A =>
    (σ A, decide (((A : O3) : Matrix (Fin 3) (Fin 3) ℝ).det = 1))
  apply Finite.of_injective f
  intro A B hAB
  simp only [f, Prod.mk.injEq] at hAB
  obtain ⟨hs, hd⟩ := hAB
  -- `C = B⁻¹ A` fixes every site
  set C : O3 := (B : O3)⁻¹ * A
  have hdetAB : ((A : O3) : Matrix (Fin 3) (Fin 3) ℝ).det =
      ((B : O3) : Matrix (Fin 3) (Fin 3) ℝ).det := by
    rcases det_orth (A : O3) with ha | ha <;> rcases det_orth (B : O3) with hb | hb <;>
      simp_all
  have hdetC : (C : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
    have hBB : (((B : O3)⁻¹ : O3) : Matrix (Fin 3) (Fin 3) ℝ).det * ((B : O3) : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
      rw [← det_mul, ← UnitaryGroup.mul_val, inv_mul_cancel, UnitaryGroup.one_val, det_one]
    simp only [C, UnitaryGroup.mul_val, det_mul, hdetAB]
    exact hBB
  have hfixC : ∀ i, (C : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ fu F i = fu F i := by
    intro i
    simp only [C, UnitaryGroup.mul_val, ← mulVec_mulVec]
    rw [← hσ A i, hs, hσ B i, mulVec_mulVec, ← UnitaryGroup.mul_val, inv_mul_cancel,
      UnitaryGroup.one_val, one_mulVec]
  have hC1 : (C : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    exact rot_fix_eq_one orth_transpose_mul hdetC (D.hu i0) (D.hu i1) (D.hu i2)
      (D.hinj.ne (by simp [i0, i1, Fin.ext_iff])) (D.hinj.ne (by simp [i0, i2, Fin.ext_iff]))
      (D.hinj.ne (by simp [i1, i2, Fin.ext_iff])) (hfixC i0) (hfixC i1) (hfixC i2)
  have : C = 1 := Subtype.ext hC1
  have : (A : O3) = B := by
    have h := congrArg (fun X => (B : O3) * X) this
    simpa [C] using h
  exact Subtype.ext this

end Symmetry2n
