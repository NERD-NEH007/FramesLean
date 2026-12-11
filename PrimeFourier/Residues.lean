import PrimeFourier.Calibration
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Complex.Circle

namespace PrimeFourier
open Polynomial Matrix
/-- Any enumeration of exactly the nonzero quadratic residues. -/
def ResidueRows {p d : ℕ} (r : Fin d ↪ Fin p) : Prop :=
  ∀ x : ZMod p, (∃ i, ((r i).val : ZMod p)=x) ↔ x≠0 ∧ IsSquare x

/-- The nonzero elements are exactly the quadratic residues. Zero may also occur. -/
def StableRows {p d : ℕ} (r : Fin d ↪ Fin p) : Prop :=
  ∀ x : ZMod p, x≠0 → ((∃ i, ((r i).val : ZMod p)=x) ↔ IsSquare x)

theorem stable_of_residue {p d : ℕ} {r : Fin d ↪ Fin p} (h : ResidueRows r) : StableRows r :=
  fun x hx => (h x).trans (and_iff_right hx)

theorem square_or_neg {p : ℕ} [hp : Fact p.Prime] (h3 : p%4=3) (a : ZMod p) (ha : a≠0) :
    IsSquare a ∨ IsSquare (-a) := by
  have hc : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n]; omega
  have half : (p/2)*2=p-1 := by omega
  have hpow : (a^(p/2))^2=1 := by rw [← pow_mul,half,ZMod.pow_card_sub_one_eq_one ha]
  have hh := sq_eq_one_iff.mp hpow
  rcases hh with hh|hh
  · left; apply (FiniteField.isSquare_iff hc ha).mpr; simpa using hh
  · right; apply (FiniteField.isSquare_iff hc (neg_ne_zero.mpr ha)).mpr
    have ho : Odd (p/2) := ⟨p/4,by omega⟩
    rw [ZMod.card,ho.neg_pow,hh,neg_neg]

private theorem residue_permute {p d : ℕ} [Fact p.Prime] (r : Fin d ↪ Fin p) (hr : StableRows r)
    (a : ZMod p) (ha : a≠0) (hs : IsSquare a) :
    ∃ σ : Equiv.Perm (Fin d), ∀ i, a*((r i).val : ZMod p)=(r (σ i)).val := by
  classical
  have h (i) : ∃ j, ((r j).val : ZMod p)=a*(r i).val := by
    by_cases hn : ((r i).val:ZMod p)=0
    · exact ⟨i,by rw [hn,mul_zero]⟩
    · exact (hr _ (mul_ne_zero ha hn)).mpr (hs.mul ((hr _ hn).mp ⟨i,rfl⟩))
  choose f hf using h
  have hri : Function.Injective fun j => ((r j).val : ZMod p) := by
    intro i j hij
    apply r.injective
    apply Fin.ext
    simpa only [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (r i).isLt,
      Nat.mod_eq_of_lt (r j).isLt] using hij
  have inj : Function.Injective f := by
    intro i j he
    apply hri; apply mul_left_cancel₀ ha
    rw [← hf,← hf,he]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),fun i => (hf i).symm⟩

private theorem norm_permute {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (σ : Equiv.Perm (Fin d)) :
    Complex.normSq (A.submatrix σ id).det=Complex.normSq A.det := by
  rw [Matrix.det_permute,Complex.normSq_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

/-- All conjugate determinants have the same modulus for the residue row set. -/
theorem stable_invariant {p d : ℕ} [hp : Fact p.Prime] (h3 : p%4=3) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (r : Fin d ↪ Fin p) (hr : StableRows r)
    (c : Fin d → ℕ) (a : ℕ) (ha : (a : ZMod p)≠0) :
    Complex.normSq ((Matrix.of fun i j : Fin d => (ζ^a)^((r i).val*c j)).det) =
    Complex.normSq ((Matrix.of fun i j : Fin d => ζ^((r i).val*c j)).det) := by
  let z : Circle := ⟨ζ,mem_sphere_zero_iff_norm.mpr (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hp.out.ne_zero)⟩
  have zp : z^p=1 := Subtype.ext (by change ζ^p=1; exact hζ.pow_eq_one)
  let χ := AddChar.zmodChar p zp
  have eval (n : ℕ) : (χ (n:ZMod p):ℂ)=ζ^n := by
    rw [show χ (n:ZMod p)=z^n from AddChar.zmodChar_apply' zp n,Circle.coe_pow]
  let A := Matrix.of fun i j : Fin d => ζ^((r i).val*c j)
  let B := Matrix.of fun i j : Fin d => (ζ^a)^((r i).val*c j)
  change Complex.normSq B.det=Complex.normSq A.det
  rcases square_or_neg h3 (a:ZMod p) ha with hs|hs
  · obtain ⟨σ,hσ⟩ := residue_permute r hr a ha hs
    have hB : B=A.submatrix σ id := by
      ext i j
      change (ζ^a)^((r i).val*c j)=ζ^((r (σ i)).val*c j)
      rw [← pow_mul,← eval,← eval,Nat.cast_mul,Nat.cast_mul,← mul_assoc,hσ,Nat.cast_mul]
    rw [hB,norm_permute]
  · obtain ⟨σ,hσ⟩ := residue_permute r hr (-a) (neg_ne_zero.mpr ha) hs
    have hB : B=(A.submatrix σ id).map (starRingEnd ℂ) := by
      ext i j
      change (ζ^a)^((r i).val*c j)=star (ζ^((r (σ i)).val*c j))
      rw [← pow_mul,← eval,← eval,Nat.cast_mul,Nat.cast_mul,← mul_assoc,Nat.cast_mul]
      have ee : (a:ZMod p)*(r i).val = -((r (σ i)).val:ZMod p) := by
        rw [← hσ,neg_mul,neg_neg]
      rw [ee,neg_mul,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj,Complex.star_def]
    have hh := (starRingEnd ℂ).map_det (A.submatrix σ id)
    change star (A.submatrix σ id).det = ((A.submatrix σ id).map (starRingEnd ℂ)).det at hh
    rw [hB,← hh,Complex.star_def,Complex.normSq_conj,norm_permute]
theorem invariant {p d : ℕ} [hp : Fact p.Prime] (h3 : p%4=3) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (r : Fin d ↪ Fin p) (hr : ResidueRows r)
    (c : Fin d → ℕ) (a : ℕ) (ha : (a : ZMod p)≠0) :
    Complex.normSq ((Matrix.of fun i j : Fin d => (ζ^a)^((r i).val*c j)).det) =
    Complex.normSq ((Matrix.of fun i j : Fin d => ζ^((r i).val*c j)).det) :=
  stable_invariant h3 hζ r (stable_of_residue hr) c a ha
end PrimeFourier
