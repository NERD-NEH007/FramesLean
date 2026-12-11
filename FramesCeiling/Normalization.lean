module
public import FramesCeiling.Objective
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Row-Gram factorization, whitening and its uniform determinant scaling. -/
public section
namespace CeilingProof
open Matrix
open scoped InnerProductSpace

noncomputable def mass {d n} (F : Mat d n) := (F * Fᴴ).det.re

theorem mass_eq_sum {d n} (F : Mat d n) :
    mass F = ∑ s : RectangularCB.ColSet d (Fin n), Complex.normSq (F.submatrix id (RectangularCB.cols s)).det :=
  (congrArg Complex.re (RectangularCB.sum_normSq F)).symm

theorem minor_le_mass {d n} (F : Mat d n) (s : RectangularCB.ColSet d (Fin n)) :
    minorSq F (RectangularCB.cols s) ≤ mass F := by
  rw [mass_eq_sum, minorSq, Complex.sq_norm]
  exact Finset.single_le_sum (f := fun a => Complex.normSq (F.submatrix id (RectangularCB.cols a)).det)
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ s)

theorem floor_le_mass {d n} {F : Mat d n} {t : ℝ} (h : Floor F t) (hd : d ≤ n) : t ≤ mass F := by
  let s : RectangularCB.ColSet d (Fin n) := ⟨Finset.univ.map (Fin.castLEEmb hd), by simp⟩
  exact (h (RectangularCB.cols s)).trans (minor_le_mass _ s)

theorem minor_left {d n} (C : Matrix (Fin d) (Fin d) ℂ) (G : Mat d n) (c : Fin d → Fin n) :
    minorSq (C * G) c = ‖C.det‖^2 * minorSq G c := by
  unfold minorSq
  change ‖(C * G.submatrix id c).det‖^2 = _
  rw [Matrix.det_mul, norm_mul, mul_pow]

theorem whiten {d n} (F : Mat d n) (hp : 0 < mass F) :
    ∃ (C : Matrix (Fin d) (Fin d) ℂ) (G : Mat d n),
      G * Gᴴ = 1 ∧ C * G = F ∧ ‖C.det‖ ^ 2 = mass F := by
  classical
  let E := EuclideanSpace ℂ (Fin n)
  let v (i : Fin d) : E := WithLp.toLp 2 (F i)
  have hi : LinearIndependent ℂ v := by
    obtain ⟨s,hs⟩ : ∃ s : RectangularCB.ColSet d (Fin n),
        (F.submatrix id (RectangularCB.cols s)).det ≠ 0 := by
      by_contra! h
      rw [mass_eq_sum] at hp
      simp [h] at hp
    let pick : E →ₗ[ℂ] (Fin d → ℂ) := LinearMap.pi fun i =>
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) (RectangularCB.cols s i)).comp
        (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap
    exact LinearIndependent.of_comp pick (Matrix.linearIndependent_rows_of_det_ne_zero hs)
  let S := Submodule.span ℂ (Set.range v)
  have hdim : Module.finrank ℂ S = d := by simpa [S] using finrank_span_eq_card hi
  let b := (stdOrthonormalBasis ℂ S).reindex (finCongr hdim)
  let row (i : Fin d) : S := ⟨v i, Submodule.subset_span ⟨i,rfl⟩⟩
  let G : Mat d n := fun i j => (b i : E) j
  let C : Mat d d := fun i j => b.repr (row i) j
  have hG : G * Gᴴ = 1 := by
    ext i j
    change inner ℂ (b j) (b i) = _
    rw [b.inner_eq_ite, Matrix.one_apply]
    simp only [eq_comm]
  have fac : C * G = F := by
    ext i j
    let evalj : S →ₗ[ℂ] ℂ := (LinearMap.proj j).comp
      ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap.comp S.subtype)
    have h := congrArg evalj (b.sum_repr (row i))
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    change (∑ k, C i k * G k j) = F i j
    exact h
  refine ⟨C,G,hG,fac,?_⟩
  have hg : F * Fᴴ = C * Cᴴ := by
    rw [← fac, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G, hG, Matrix.one_mul]
  rw [mass, hg, Matrix.det_mul C Cᴴ, Matrix.det_conjTranspose C, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem normalize_floor {d n} (F : Mat d n) {t : ℝ} (ht : Floor F t) (hp : 0 < mass F) :
    ∃ G : Mat d n, G * Gᴴ = 1 ∧ Floor G (t / mass F) := by
  obtain ⟨C,G,hG,fac,sc⟩ := whiten F hp
  refine ⟨G,hG,fun c => (div_le_iff₀ hp).mpr ?_⟩
  have hc := ht c
  rw [← fac, minor_left, sc, mul_comm] at hc
  exact hc

end CeilingProof
