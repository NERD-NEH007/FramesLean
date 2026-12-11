import PrimeFourier.Normalized

namespace PrimeFourier
open Matrix
/-- Adjoin the zero Fourier row before the ordered residue rows. -/
def zeroRows {p d : ℕ} [NeZero p] (r : Fin d ↪ Fin p) (hr : ResidueRows r) : Fin (d+1) ↪ Fin p where
  toFun := Fin.cons 0 r
  inj' := by
    have hz (i) : r i≠0 := by
      intro h
      obtain ⟨hn,_⟩ := (hr _).mp ⟨i,rfl⟩
      simp [h] at hn
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp
    · simp [Ne.symm (hz _)]
    · simp [hz]
    · simp [r.injective.eq_iff]

theorem stable_zeroRows {p d : ℕ} [NeZero p] (r : Fin d ↪ Fin p) (hr : ResidueRows r) :
    StableRows (zeroRows r hr) := by
  intro x hx
  constructor
  · rintro ⟨i,h⟩
    refine Fin.cases ?_ (fun j => ?_) i h
    · intro e; change ((0:ℕ):ZMod p)=x at e;simp [← e] at hx
    · intro e;exact ((hr x).mp ⟨j,e⟩).2
  · intro h
    obtain ⟨i,hi⟩ := (hr x).mpr ⟨hx,h⟩
    exact ⟨i.succ,hi⟩

noncomputable def border {p d : ℕ} [NeZero p] (r : Fin d ↪ Fin p) (hr : ResidueRows r) (z : ℂ) :
    Matrix (Fin (d+1)) (Option (Fin p)) ℂ := fun i col =>
  match col with
  | none => if i=0 then (Real.sqrt 2:ℂ)⁻¹ else 0
  | some j => (if i=0 then (Real.sqrt 2:ℂ)⁻¹ else 1)*residueFrame (zeroRows r hr) z i j

theorem finite_border {p d : ℕ} [NeZero p] (r : Fin d ↪ Fin p) (hr : ResidueRows r) (z : ℂ)
    (c : Fin (d+1) ↪ Fin p) :
    Complex.normSq (((border r hr z).submatrix id (fun j => some (c j))).det)=
      (1/2:ℝ)*(volume (zeroRows r hr) c z/(p:ℝ)^(d+1)) := by
  let v (i : Fin (d+1)) : ℂ := if i=0 then (Real.sqrt 2:ℂ)⁻¹ else 1
  have he : (border r hr z).submatrix id (fun j => some (c j))=
      diagonal v*((residueFrame (zeroRows r hr) z).submatrix id c) := by ext i j;rw [diagonal_mul];rfl
  have hv : Complex.normSq (Real.sqrt 2:ℂ)⁻¹=1/2 := by
    rw [Complex.normSq_inv,Complex.normSq_ofReal,← sq,Real.sq_sqrt (by norm_num)];norm_num
  rw [he,det_mul,det_diagonal,map_mul,minor_scale]
  simp [v,hv]

theorem border_floor_finite {p k : ℕ} [hp : Fact p.Prime] (hpk : p=4*k+3) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (r : Fin (2*k+1) ↪ Fin p) (hr : ResidueRows r)
    (c : Fin (2*k+1+1) ↪ Fin p) :
    (1/2:ℝ)*(1/(p:ℝ)^(k+1))≤Complex.normSq (((border r hr ζ).submatrix id (fun j => some (c j))).det) := by
  have pos : (0:ℝ)<p := by exact_mod_cast hp.out.pos
  have hn : (2*k+1+1)*(2*k+1+1-1)=(k+1)*(p-1) := by
    rw [hpk,show 2*k+1+1-1=2*k+1 by omega,show 4*k+3-1=4*k+2 by omega];ring
  have hm := stable_reference (by omega : p%4=3) hn hζ _ (stable_zeroRows r hr)
  have h := stable_floor (by omega : p%4=3) hζ _ c (stable_zeroRows r hr)
  rw [hm] at h
  rw [finite_border]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  conv_lhs => rw [show 2*k+1+1=(k+1)+(k+1) by omega,pow_add]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg pos.le (k+1))
end PrimeFourier
