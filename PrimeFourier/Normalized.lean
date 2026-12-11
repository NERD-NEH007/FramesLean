import PrimeFourier.Optimal

namespace PrimeFourier
open Matrix
noncomputable def residueFrame {p d : ℕ} (r : Fin d ↪ Fin p) (z : ℂ) : Matrix (Fin d) (Fin p) ℂ :=
  (Real.sqrt p : ℂ)⁻¹ • Matrix.of fun i j => z^((r i).val*j.val)

theorem minor_scale {p d : ℕ} (r c : Fin d ↪ Fin p) (z : ℂ) :
    Complex.normSq (((residueFrame r z).submatrix id c).det)=volume r c z/(p:ℝ)^d := by
  change Complex.normSq (((Real.sqrt p:ℂ)⁻¹ •
    (Matrix.of fun i j : Fin d => z^((r i).val*(c j).val))).det)=_
  rw [Matrix.det_smul,Complex.normSq_mul,map_pow,Complex.normSq_inv,Complex.normSq_ofReal,← sq,
    Real.sq_sqrt (Nat.cast_nonneg _),Fintype.card_fin,inv_pow,div_eq_inv_mul]
  rfl

theorem progression_value {p k : ℕ} [hp : Fact p.Prime] (hpk : p=4*k+3) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (r c : Fin (2*k+1) ↪ Fin p) (hr : ResidueRows r)
    (a b : ℕ) (hb : (b:ZMod p)≠0)
    (hAP : ∀ j, ((c j).val:ZMod p)=(a:ZMod p)+b*j.val) :
    volume r c ζ=(p:ℝ)^k := by
  let z : Circle := ⟨ζ,mem_sphere_zero_iff_norm.mpr (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hp.out.ne_zero)⟩
  have zp : z^p=1 := Subtype.ext (by change ζ^p=1; exact hζ.pow_eq_one)
  let χ := AddChar.zmodChar p zp
  have ev (n : ℕ) : (χ (n:ZMod p):ℂ)=ζ^n := by
    rw [show χ (n:ZMod p)=z^n from AddChar.zmodChar_apply' zp n,Circle.coe_pow]
  let A := Matrix.of fun i j : Fin (2*k+1) => (ζ^b)^((r i).val*j.val)
  let v := fun i => ζ^((r i).val*a)
  have hmat : (Matrix.of fun i j : Fin (2*k+1) => ζ^((r i).val*(c j).val))=diagonal v*A := by
    ext i j
    rw [Matrix.of_apply,Matrix.diagonal_mul]
    change ζ^((r i).val*(c j).val)=ζ^((r i).val*a)*(ζ^b)^((r i).val*j.val)
    rw [← pow_mul,← pow_add,← ev,← ev,Nat.cast_mul,hAP]
    push_cast
    ring_nf
  have hz1 : Complex.normSq ζ=1 := by rw [Complex.normSq_eq_norm_sq,
    Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hp.out.ne_zero];norm_num
  rw [volume,hmat,Matrix.det_mul,Matrix.det_diagonal,Complex.normSq_mul,map_prod]
  simp only [v,map_pow,hz1,one_pow,Finset.prod_const_one,one_mul]
  have h := invariant (by omega : p%4=3) hζ r hr Fin.val b hb
  apply h.trans
  simpa only [reference,Matrix.vandermonde,pow_mul] using reference_value hpk hζ r hr

theorem exact_family {p k : ℕ} [hp : Fact p.Prime] (hpk : p=4*k+3) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (r : Fin (2*k+1) ↪ Fin p) (hr : ResidueRows r) :
    IsLeast {n : ℝ | ∃ c : Fin (2*k+1) ↪ Fin p,
      n=Complex.normSq (((residueFrame r ζ).submatrix id c).det)} (1/(p:ℝ)^(k+1)) ∧
    ∀ (c : Fin (2*k+1) ↪ Fin p) (a b : ℕ), (b:ZMod p)≠0 →
      (∀ j, ((c j).val:ZMod p)=(a:ZMod p)+b*j.val) →
      Complex.normSq (((residueFrame r ζ).submatrix id c).det)=1/(p:ℝ)^(k+1) := by
  have pos : (0:ℝ)<p := by exact_mod_cast hp.out.pos
  have val : (p:ℝ)^k/(p:ℝ)^(2*k+1)=1/(p:ℝ)^(k+1) := by
    rw [show 2*k+1=k+(k+1) by omega,pow_add]; field_simp
  have ap (c : Fin (2*k+1) ↪ Fin p) (a b : ℕ) (hb : (b:ZMod p)≠0)
      (h : ∀ j, ((c j).val:ZMod p)=(a:ZMod p)+b*j.val) :
      Complex.normSq (((residueFrame r ζ).submatrix id c).det)=1/(p:ℝ)^(k+1) := by
    rw [minor_scale,progression_value hpk hζ r c hr a b hb h,val]
  refine ⟨⟨?_,?_⟩,ap⟩
  · let c : Fin (2*k+1) ↪ Fin p := Fin.castLEEmb (by omega)
    refine ⟨c,(ap c 0 1 (by simp) (by intro j; simp [c])).symm⟩
  · rintro _ ⟨c,rfl⟩
    rw [minor_scale,← val]
    apply div_le_div_of_nonneg_right _ (pow_nonneg pos.le _)
    rw [← reference_value hpk hζ r hr]
    exact residue_floor (by omega) hζ r c hr
end PrimeFourier
