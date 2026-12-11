import PrimeFourier.Border

namespace PrimeFourier
open Matrix
private theorem extract {ι : Type*} {p : ℕ} (f : ι → Option (Fin p))
    (hi : Function.Injective f) (h : ∀ i,f i≠none) : ∃ c : ι ↪ Fin p, ∀ i,f i=some (c i) := by
  have ex (i) : ∃ j,f i=some j := by cases e : f i with
    | none => exact ((h i) e).elim
    | some a => exact ⟨a,rfl⟩
  choose g hg using ex
  exact ⟨⟨g,fun i j e => hi ((hg i).trans ((congrArg some e).trans (hg j).symm))⟩,hg⟩

theorem border_pivot {p d : ℕ} [NeZero p] (r : Fin d ↪ Fin p) (hr : ResidueRows r) (z : ℂ)
    (s : Fin (d+1) ↪ Option (Fin p)) (a : Fin (d+1)) (ha : s a=none)
    (c : Fin d ↪ Fin p) (hc : ∀ j,s (a.succAbove j)=some (c j)) :
    Complex.normSq (((border r hr z).submatrix id s).det)=
      (1/2:ℝ)*Complex.normSq (((residueFrame r z).submatrix id c).det) := by
  let A := (border r hr z).submatrix id s
  have sub : A.submatrix (0:Fin (d+1)).succAbove a.succAbove=(residueFrame r z).submatrix id c := by
    ext i j
    change border r hr z i.succ (s (a.succAbove j))=_
    rw [hc]
    change (if i.succ=0 then (Real.sqrt 2:ℂ)⁻¹ else 1)*residueFrame (zeroRows r hr) z i.succ (c j)=_
    rw [if_neg (Fin.succ_ne_zero _),one_mul];rfl
  have e := det_succ_column A a
  rw [Finset.sum_eq_single 0] at e
  · have val : A 0 a=(Real.sqrt 2:ℂ)⁻¹ := by change border r hr z 0 (s a)=_; rw [ha];simp [border]
    change Complex.normSq A.det=_
    rw [e,val,sub,map_mul,map_mul,map_pow,Complex.normSq_inv,Complex.normSq_ofReal,← sq,
      Real.sq_sqrt (by norm_num)]
    norm_num
  · intro b _ hb
    have val : A b a=0 := by change border r hr z b (s a)=_;rw [ha];simp [border,hb]
    rw [val,mul_zero,zero_mul]
  · simp

/-- Minimum of the bordered Paley harmonic frame, including all column sets. -/
theorem paley_family {p k : ℕ} [hp : Fact p.Prime] (hpk : p=4*k+3) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (r : Fin (2*k+1) ↪ Fin p) (hr : ResidueRows r) :
    IsLeast {m : ℝ | ∃ s : Fin (2*k+1+1) ↪ Option (Fin p),
      m=Complex.normSq (((border r hr ζ).submatrix id s).det)} ((1/2:ℝ)*(1/(p:ℝ)^(k+1))) := by
  obtain ⟨⟨⟨c,he⟩,lower⟩,_⟩ := exact_family hpk hζ r hr
  constructor
  · let s : Fin (2*k+1+1) ↪ Option (Fin p) := {
      toFun := Fin.cons none (fun i => some (c i))
      inj' := by
        intro i j
        refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;> simp [c.injective.eq_iff] }
    exact ⟨s,by rw [border_pivot r hr ζ s 0 rfl c (fun _ => rfl),he]⟩
  · rintro _ ⟨s,rfl⟩
    by_cases h : ∃ a,s a=none
    · obtain ⟨a,ha⟩ := h
      have avoid (j) : s (a.succAbove j)≠none := by
        intro e; exact Fin.succAbove_ne a j (s.injective (e.trans ha.symm))
      obtain ⟨c,hc⟩ := extract _ (s.injective.comp (Fin.succAbove_right_injective)) avoid
      rw [border_pivot r hr ζ s a ha c hc]
      exact mul_le_mul_of_nonneg_left (lower ⟨c,rfl⟩) (by norm_num)
    · push Not at h
      obtain ⟨c,hc⟩ := extract _ s.injective h
      have eq : (fun j => s j)=(fun j => some (c j)) := funext hc
      change _≤Complex.normSq (((border r hr ζ).submatrix id (fun j => s j)).det)
      rw [eq];exact border_floor_finite hpk hζ r hr c

theorem paley_relative_density (k : ℕ) :
    (((4*k+3+1).choose (2*k+1+1):ℝ)*((1/2:ℝ)*(1/(4*k+3:ℝ)^(k+1)))) =
    ((4*k+3).choose (2*k+1):ℝ)/(4*k+3:ℝ)^(k+1) := by
  have h := Nat.choose_symm (n:=4*k+3) (k:=2*k+1) (by omega)
  rw [show 4*k+3-(2*k+1)=2*k+1+1 by omega] at h
  rw [Nat.choose_succ_succ,h,Nat.cast_add]
  ring
end PrimeFourier
