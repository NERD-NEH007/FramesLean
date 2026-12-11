module
public import FramesCeiling.Statement
public import RectangularCB.Complex

/-! Finite minima, feasible thresholds and the supremum bridge for Theorem B. -/
@[expose] public section
namespace CeilingProof
open Matrix FramesCeiling
abbrev Mat (d n : ℕ) := Matrix (Fin d) (Fin n) ℂ
noncomputable def minorSq {d n} (F : Mat d n) (c : Fin d → Fin n) := ‖(F.submatrix id c).det‖ ^ 2
def Floor {d n} (F : Mat d n) (t : ℝ) : Prop := ∀ c : Fin d ↪o Fin n, t ≤ minorSq F c
def AtRank (d n : ℕ) : Prop := ∀ (F : Mat d n), F * Fᴴ = 1 →
  ∀ t : ℝ, Floor F t → (n.choose d : ℝ) * t ≤ 5/6

theorem min_le {𝕂 : Type*} [RCLike 𝕂] {d n} (F : Matrix (Fin d) (Fin n) 𝕂)
    (hd : d ≤ n) (c : Fin d ↪o Fin n) : minDet F hd ≤ ‖(F.submatrix id c).det‖^2 := by
  let _ := Fintype.ofFinite (Fin d ↪o Fin n)
  unfold minDet
  apply Finset.inf'_le
  exact Finset.mem_univ _

theorem le_min {𝕂 : Type*} [RCLike 𝕂] {d n} (F : Matrix (Fin d) (Fin n) 𝕂)
    (hd : d ≤ n) (t : ℝ) (h : ∀ c : Fin d ↪o Fin n, t ≤ ‖(F.submatrix id c).det‖^2) :
    t ≤ minDet F hd := by
  unfold minDet
  apply Finset.le_inf'
  exact fun c _ => h c

theorem floor_injective {d n} {F : Mat d n} {t : ℝ} (ht : Floor F t)
    (c : Fin d ↪ Fin n) : t ≤ minorSq F c := by
  obtain ⟨⟨s,p⟩,rfl⟩ := RectangularCB.enumeration.surjective c
  have h := ht (RectangularCB.cols s)
  unfold minorSq at *
  have hp := Matrix.det_permute' p (F.submatrix id (RectangularCB.cols s))
  change t ≤ ‖((F.submatrix id (RectangularCB.cols s)).submatrix id p).det‖^2
  rw [hp, norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hs | hs <;> simpa [hs] using h

theorem coordinate_parseval {𝕂 : Type*} [RCLike 𝕂] {d n} (h : d ≤ n) :
    let F : Matrix (Fin d) (Fin n) 𝕂 := fun i j => if Fin.castLE h i = j then 1 else 0
    F * Fᴴ = 1 := by
  dsimp only
  ext i j
  change (∑ k : Fin n, (if Fin.castLE h i = k then (1 : 𝕂) else 0) *
    star (if Fin.castLE h j = k then (1 : 𝕂) else 0)) = (if i = j then 1 else 0)
  rw [Finset.sum_eq_single (Fin.castLE h i)]
  · by_cases hij : i = j <;> simp [hij, (Fin.castLE_injective h).eq_iff, eq_comm]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

theorem floors_nonempty (𝕂 : Type*) [RCLike 𝕂] : Signatures.floors_nonempty 𝕂 := by
  intro d n hd
  exact ⟨0, _, coordinate_parseval hd, fun _ => sq_nonneg _⟩

theorem floor_le_one {d n} (hd : d ≤ n) {t : ℝ} (ht : FeasibleFloor ℂ d n t) : t ≤ 1 := by
  obtain ⟨F,hF,h⟩ := ht
  let s : RectangularCB.ColSet d (Fin n) := ⟨Finset.univ.map (Fin.castLEEmb hd), by simp⟩
  have hh := h (RectangularCB.cols s)
  rw [Complex.sq_norm] at hh
  rw [← RectangularCB.sum_normSq_parseval F hF]
  apply hh.trans
  exact Finset.single_le_sum (f := fun a => Complex.normSq (F.submatrix id (RectangularCB.cols a)).det)
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ s)

theorem floors_bddAbove : Signatures.floors_bddAbove ℂ :=
  fun _ _ hd => ⟨1, fun _ ht => floor_le_one hd ht⟩

theorem floor_equivalence (𝕂 : Type*) [RCLike 𝕂] : Signatures.pointwise_iff_floor 𝕂 := by
  constructor
  · intro H d n hd he hn t ht
    obtain ⟨F,hF,h⟩ := ht
    exact (mul_le_mul_of_nonneg_left (le_min F (by omega) t h) (Nat.cast_nonneg _)).trans
      (H d n hd he hn F hF)
  · intro H d n hd he hn F hF
    exact H d n hd he hn _ ⟨F,hF,min_le F (by omega)⟩

theorem sup_bridge (𝕂 : Type*) [RCLike 𝕂] : Signatures.sup_of_pointwise 𝕂 := by
  intro H hn _ d n hd he h5
  have hdn : d ≤ n := by omega
  have hpos : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hdn
  rw [rho, mul_comm, ← le_div_iff₀ hpos]
  apply csSup_le (hn d n hdn)
  intro t ht
  apply (le_div_iff₀ hpos).mpr
  rw [mul_comm]
  exact (floor_equivalence 𝕂).mp H d n hd he h5 t ht

end CeilingProof
