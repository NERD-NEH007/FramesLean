import Five.Evaluation
import Five.Census
import Five.Classification
import Unbiased.Minor
import Mathlib.Tactic.IntervalCases

namespace FiveCensus
open Matrix Finset

noncomputable def W : Matrix I I ℂ := Matrix.of fun i j => χ (i*j)
private theorem floor_of_score (d : ℕ) (v : ℤ × ℤ) (h : v ∈ values d) (hd : d≤5) :
    (5-Real.sqrt 5)/50 ≤ ((v.1:ℝ)+v.2*Real.sqrt 5)/(4*5^d) := by
  have h0 := Real.sqrt_nonneg (5:ℝ)
  interval_cases d <;> simp [values] at h
  all_goals first | subst v | rcases h with rfl | rfl
  all_goals (norm_num; linarith)

private theorem sorted_floor {d : ℕ} (r c : Fin d → I) (hr : StrictMono r) (hc : StrictMono c) :
    (5-Real.sqrt 5)/50 ≤ Complex.normSq (W.submatrix r c).det/5^d := by
  have hd : d≤5 := by simpa using Fintype.card_le_of_injective r hr.injective
  have h := floor_of_score d _ (enumerated r c hr hc) hd
  rw [← norm_evaluate,← det_evaluate] at h
  convert h using 1
  change _ = 4*Complex.normSq (W.submatrix r c).det/(4*5^d)
  ring
private theorem sort_embed {d : ℕ} (r : Fin d ↪ I) : ∃ (u : Fin d ↪o I) (p : Equiv.Perm (Fin d)), ∀ i,r i=u (p i) := by
  classical
  let s := Finset.univ.map r
  have hs : s.card=d := by simp [s]
  let u := s.orderEmbOfFin hs
  have h (i : Fin d) : ∃ j,u j=r i := by
    apply (s.range_orderEmbOfFin hs).ge
    simp [s]
  choose f hf using h
  have hi : Function.Injective f := fun i j hh => r.injective ((hf i).symm.trans ((congrArg u hh).trans (hf j)))
  exact ⟨u,Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),fun i => (hf i).symm⟩

private theorem perm_norm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (p q : Equiv.Perm (Fin d)) :
    Complex.normSq (A.submatrix p q).det=Complex.normSq A.det := by
  have he : A.submatrix p q=(A.submatrix id q).submatrix p id := rfl
  rw [he,Matrix.det_permute,Matrix.det_permute',map_mul,map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h|h <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign q) with a|a <;> simp [h,a]

theorem fourier_floor {d : ℕ} (r c : Fin d ↪ I) :
    (5-Real.sqrt 5)/50 ≤ Complex.normSq (W.submatrix r c).det/5^d := by
  obtain ⟨u,p,hp⟩ := sort_embed r
  obtain ⟨v,q,hq⟩ := sort_embed c
  have he : W.submatrix r c=(W.submatrix u v).submatrix p q := by ext i j; simp [hp,hq]
  rw [he,perm_norm]
  exact sorted_floor _ _ u.strictMono v.strictMono

noncomputable def unitaryForm (H : Five.HMatrix) : Matrix I I ℂ :=
  (Real.sqrt 5 : ℂ)⁻¹ • (Matrix.of fun i j => (H i j:ℂ))

theorem exact_unbiased_five (H : Five.HMatrix) (ho : Five.Orthogonal H) :
    IsLeast {m : ℝ | ∃ (d : ℕ) (r c : Fin d ↪ I),
      m=(1/2:ℝ)^5*Complex.normSq ((unitaryForm H).submatrix r c).det} ((5-Real.sqrt 5)/1600) := by
  obtain ⟨u,v,σ,τ,eq⟩ := Five.classification H ho primitive
  have compare {d : ℕ} (r c : Fin d ↪ I) :
      Complex.normSq ((unitaryForm H).submatrix r c).det =
      Complex.normSq (W.submatrix (r.trans σ.toEmbedding) (c.trans τ.toEmbedding)).det/5^d := by
    let A := W.submatrix (r.trans σ.toEmbedding) (c.trans τ.toEmbedding)
    have mat : (unitaryForm H).submatrix r c=(Real.sqrt 5:ℂ)⁻¹ •
        (diagonal (fun i => (u (r i):ℂ))*A*diagonal (fun j => (v (c j):ℂ))) := by
      ext i j
      simp only [unitaryForm,Matrix.submatrix_apply,Matrix.smul_apply,Matrix.of_apply,Matrix.mul_diagonal,
        Matrix.diagonal_mul,smul_eq_mul]
      rw [eq]
      change _=(Real.sqrt 5:ℂ)⁻¹*((u (r i):ℂ)*zeta^((σ (r i))*(τ (c j))).val*v (c j))
      ring
    rw [mat,Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
    simp only [map_mul,map_pow,map_prod,Circle.normSq_coe,Finset.prod_const_one,one_mul,mul_one,
      Complex.normSq_inv,Complex.normSq_ofReal,← sq,Real.sq_sqrt (by norm_num : (0:ℝ)≤5),Fintype.card_fin,
      inv_pow,div_eq_inv_mul]
    rfl
  constructor
  · let f : Fin 2 ↪ I := Fin.castLEEmb (by decide)
    let r := f.trans σ.symm.toEmbedding
    let c := f.trans τ.symm.toEmbedding
    refine ⟨2,r,c,?_⟩
    rw [compare]
    have hp : r.trans σ.toEmbedding=f := by ext i; exact congrArg Fin.val (σ.apply_symm_apply (f i))
    have hq : c.trans τ.toEmbedding=f := by ext i; exact congrArg Fin.val (τ.apply_symm_apply (f i))
    rw [hp,hq]
    have hs : score (terms 2 f f)=(10,-2) := by decide +kernel
    have hn := norm_evaluate (terms 2 f f)
    rw [hs,← det_evaluate] at hn
    change 4*Complex.normSq (W.submatrix f f).det=(10:ℤ)+(-2:ℤ)*Real.sqrt 5 at hn
    push_cast at hn
    linarith
  · rintro _ ⟨d,r,c,rfl⟩
    rw [compare]
    linarith [fourier_floor (r.trans σ.toEmbedding) (c.trans τ.toEmbedding)]
end FiveCensus
