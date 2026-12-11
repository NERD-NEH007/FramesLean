import Uniqueness.Orbit
import FramesTau.TauBound

namespace Uniqueness
open Matrix Frames36 FramesTau

theorem eig_closed (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsHermitian) (lo hi : ℝ)
    (hlo : ∀ v : Fin 3 → ℂ, v ≠ 0 → lo * nsq v ≤ (star v ⬝ᵥ (A *ᵥ v)).re)
    (hhi : ∀ v : Fin 3 → ℂ, v ≠ 0 → (star v ⬝ᵥ (A *ᵥ v)).re ≤ hi * nsq v) (i : Fin 3) :
    lo ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ hi := by
  obtain ⟨v, hv0, hvA⟩ : ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ A *ᵥ v = (hA.eigenvalues i) • v :=
    ⟨_, (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i), hA.mulVec_eigenvectorBasis i⟩
  have hre : (star v ⬝ᵥ (A *ᵥ v)).re = hA.eigenvalues i * nsq v := by
    rw [hvA, dotProduct_smul, Complex.smul_re, dot_self_re, smul_eq_mul]
  have hp := nsq_pos v hv0
  have h1 := hlo v hv0
  have h2 := hhi v hv0
  rw [hre] at h1 h2
  exact ⟨le_of_mul_le_mul_right h1 hp, le_of_mul_le_mul_right h2 hp⟩

theorem box_closed (a l0 l1 l2 : ℝ) (hab : a * (1 - a) = 1 / 12) (ha : 0 < a) (h2a : 0 < 1 - 2 * a)
    (h0 : a ≤ l0) (h0' : l0 ≤ 1 - a) (h1 : a ≤ l1) (h1' : l1 ≤ 1 - a) (h2 : a ≤ l2) (h2' : l2 ≤ 1 - a) :
    1 / 12 * (l0 + l1 + l2 - 1) ≤ l0 * l1 * l2 := by
  have key : (1 - 2 * a) * (l0 * l1 * l2 - a * (1 - a) * (l0 + l1 + l2 - 1)) =
      a * (1 - a - l0) * (1 - a - l1) * (1 - a - l2) + (1 - a) * (l0 - a) * (l1 - a) * (l2 - a) := by ring
  have p1 : 0 ≤ a * (1 - a - l0) * (1 - a - l1) * (1 - a - l2) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha.le (by linarith)) (by linarith)) (by linarith)
  have p2 : 0 ≤ (1 - a) * (l0 - a) * (l1 - a) * (l2 - a) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  rw [hab] at key
  have hpos : 0 ≤ l0 * l1 * l2 - 1 / 12 * (l0 + l1 + l2 - 1) := by
    apply nonneg_of_mul_nonneg_right _ h2a
    linarith
  linarith

theorem minor_of_closed_box (F : Matrix (Fin 3) (Fin 6) ℂ) (a b c : Fin 6)
    (hlo : ∀ v : Fin 3 → ℂ, v ≠ 0 → tstar * nsq v ≤ qf F a b c v)
    (hhi : ∀ v : Fin 3 → ℂ, v ≠ 0 → qf F a b c v ≤ (1 - tstar) * nsq v) :
    1 / 12 * (w F a + w F b + w F c - 1) ≤ N F a b c := by
  have hA := Matrix.isHermitian_mul_conjTranspose_self (F.submatrix id ![a, b, c])
  have hq : ∀ v : Fin 3 → ℂ,
      (star v ⬝ᵥ ((F.submatrix id ![a, b, c] * (F.submatrix id ![a, b, c])ᴴ) *ᵥ v)).re = qf F a b c v := by
    intro v
    rw [← qf_eq F a b c v, Complex.ofReal_re]
    rfl
  have he : ∀ i, tstar ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1 - tstar := fun i =>
    eig_closed _ hA tstar (1 - tstar) (fun v hv => by rw [hq]; exact hlo v hv)
      (fun v hv => by rw [hq]; exact hhi v hv) i
  have hdet := hA.det_eq_prod_eigenvalues
  have htr := hA.trace_eq_sum_eigenvalues
  rw [det_A] at hdet
  rw [trace_A] at htr
  simp only [Fin.prod_univ_three, Fin.sum_univ_three] at hdet htr
  have hN : N F a b c = hA.eigenvalues 0 * hA.eigenvalues 1 * hA.eigenvalues 2 := by
    apply Complex.ofReal_injective
    rw [hdet, Complex.ofReal_mul, Complex.ofReal_mul]
    rfl
  have hW : w F a + w F b + w F c = hA.eigenvalues 0 + hA.eigenvalues 1 + hA.eigenvalues 2 := by
    apply Complex.ofReal_injective
    rw [htr, Complex.ofReal_add, Complex.ofReal_add]
    rfl
  rw [hN, hW]
  exact box_closed tstar _ _ _ tstar_mul tstar_pos tstar_lt (he 0).1 (by linarith [(he 0).2]) (he 1).1
    (by linarith [(he 1).2]) (he 2).1 (by linarith [(he 2).2])

end Uniqueness
