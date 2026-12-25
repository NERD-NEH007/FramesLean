import CenteredCodimTwo.Proof

/-!
The twelve pinned theorems, word for word, each proved from the proof modules and tied to its pinned version.
-/
namespace CenteredCodimTwo.Release
open Matrix

variable {r : ℕ}

theorem exists_spacing (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (hF : F ∈ centered r) : ∃ t, IsSpacing F t :=
  CenteredCodimTwoProof.exists_spacing F hF

theorem exists_frame_of_spacing (t : Fin (r + 2) → ℝ) (h0 : ∑ i, t i = 0) (h1 : ∑ i, t i ^ 2 = 1) :
    ∃ F ∈ centered r, IsSpacing F t :=
  CenteredCodimTwoProof.exists_frame_of_spacing t h0 h1

theorem minor_eq (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (hF : F ∈ centered r) (t : Fin (r + 2) → ℝ)
    (ht : IsSpacing F t) (c : Fin r ↪o Fin (r + 2)) {i j : Fin (r + 2)} (hij : i ≠ j)
    (hc : Set.range c = {i, j}ᶜ) : minor F c = (t j - t i) ^ 2 / ((r : ℝ) + 2) :=
  CenteredCodimTwoProof.minor_eq F t ht c hc

theorem least_le_value (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (hF : F ∈ centered r) : least F ≤ value r :=
  CenteredCodimTwoProof.least_le_value F hF

theorem isGreatest_value (r : ℕ) : IsGreatest (least '' centered r) (value r) :=
  CenteredCodimTwoProof.isGreatest_value r

theorem least_eq_value_iff (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (hF : F ∈ centered r) :
    least F = value r ↔ ∃ σ : Equiv.Perm (Fin (r + 2)), Fᴴ * F = (equalProj r).submatrix σ σ :=
  CenteredCodimTwoProof.least_eq_value_iff F hF

theorem optimum_unique (F G : Matrix (Fin r) (Fin (r + 2)) ℝ) (hF : F ∈ centered r) (hG : G ∈ centered r)
    (hF' : least F = value r) (hG' : least G = value r) :
    ∃ (A : Matrix (Fin r) (Fin r) ℝ) (σ : Equiv.Perm (Fin (r + 2))),
      A * Aᵀ = 1 ∧ G = A * F.submatrix id σ :=
  CenteredCodimTwoProof.optimum_unique F G hF hG hF' hG'

theorem least_le_gapBound (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (hF : F ∈ centered r) (t : Fin (r + 2) → ℝ)
    (ht : IsSpacing F t) {h R : ℝ} (hh : 0 < h) (hgap : ∀ i : Fin (r + 1), h ≤ t i.succ - t i.castSucc)
    (hatt : ∃ i : Fin (r + 1), t i.succ - t i.castSucc = h) (k : Fin (r + 1))
    (hk : t k.succ - t k.castSucc = R * h) : least F ≤ gapBound r k R :=
  CenteredCodimTwoProof.least_le_gapBound F t ht hh hgap hatt k hk

theorem gapBound_eq_iff (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (hF : F ∈ centered r) (t : Fin (r + 2) → ℝ)
    (ht : IsSpacing F t) {h R : ℝ} (hh : 0 < h) (hgap : ∀ i : Fin (r + 1), h ≤ t i.succ - t i.castSucc)
    (hatt : ∃ i : Fin (r + 1), t i.succ - t i.castSucc = h) (k : Fin (r + 1))
    (hk : t k.succ - t k.castSucc = R * h) :
    least F = gapBound r k R ↔ ∀ i : Fin (r + 1), i ≠ k → t i.succ - t i.castSucc = h :=
  CenteredCodimTwoProof.gapBound_eq_iff F t ht hh hgap hatt k hk

theorem gapBound_attained (hr : 1 ≤ r) (k : Fin (r + 1)) {R : ℝ} (hR : 1 ≤ R) :
    ∃ F ∈ centered r, ∃ (t : Fin (r + 2) → ℝ) (h : ℝ), IsSpacing F t ∧ 0 < h ∧
      (∀ i : Fin (r + 1), i ≠ k → t i.succ - t i.castSucc = h) ∧ t k.succ - t k.castSucc = R * h ∧
        least F = gapBound r k R :=
  CenteredCodimTwoProof.gapBound_attained hr k hR

theorem threeFrame_spec : threeFrame ∈ centered 1 ∧ least threeFrame = 1 / 6 ∧ value 1 = 1 / 6 :=
  CenteredCodimTwoProof.threeFrame_spec

theorem fourFrame_spec : fourFrame ∈ centered 2 ∧ least fourFrame = 1 / 20 ∧ value 2 = 1 / 20 :=
  CenteredCodimTwoProof.fourFrame_spec

end CenteredCodimTwo.Release

example : type_of% @CenteredCodimTwo.Release.exists_spacing = type_of% @CenteredCodimTwo.exists_spacing := rfl
example : type_of% @CenteredCodimTwo.Release.exists_frame_of_spacing = type_of% @CenteredCodimTwo.exists_frame_of_spacing := rfl
example : type_of% @CenteredCodimTwo.Release.minor_eq = type_of% @CenteredCodimTwo.minor_eq := rfl
example : type_of% @CenteredCodimTwo.Release.least_le_value = type_of% @CenteredCodimTwo.least_le_value := rfl
example : type_of% @CenteredCodimTwo.Release.isGreatest_value = type_of% @CenteredCodimTwo.isGreatest_value := rfl
example : type_of% @CenteredCodimTwo.Release.least_eq_value_iff = type_of% @CenteredCodimTwo.least_eq_value_iff := rfl
example : type_of% @CenteredCodimTwo.Release.optimum_unique = type_of% @CenteredCodimTwo.optimum_unique := rfl
example : type_of% @CenteredCodimTwo.Release.least_le_gapBound = type_of% @CenteredCodimTwo.least_le_gapBound := rfl
example : type_of% @CenteredCodimTwo.Release.gapBound_eq_iff = type_of% @CenteredCodimTwo.gapBound_eq_iff := rfl
example : type_of% @CenteredCodimTwo.Release.gapBound_attained = type_of% @CenteredCodimTwo.gapBound_attained := rfl
example : type_of% @CenteredCodimTwo.Release.threeFrame_spec = type_of% @CenteredCodimTwo.threeFrame_spec := rfl
example : type_of% @CenteredCodimTwo.Release.fourFrame_spec = type_of% @CenteredCodimTwo.fourFrame_spec := rfl
