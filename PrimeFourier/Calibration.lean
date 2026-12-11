import PrimeFourier.NormProduct

namespace PrimeFourier
open Polynomial Matrix
/-- A primitive-root conjugacy class on which the Fourier determinant and its
Vandermonde factor have constant squared moduli has the progression lower bound. -/
theorem progression_floor {p d n : ℕ} (hn : 0<n) (P : ℤ[X]) (hm : P.Monic) (hd : P.natDegree=n)
    (v : Fin n → ℂ) (hi : Function.Injective v) (hv : ∀ i, aeval (v i) P=0)
    (r c : Fin d ↪ Fin p) (volume ref : ℝ) (hp : 0<volume) (hr : 0<ref)
    (hc : ∀ a, Complex.normSq ((Matrix.of fun i j : Fin d => (v a)^((r i).val*(c j).val)).det)=volume)
    (hb : ∀ a, Complex.normSq ((vandermonde fun i => (v a)^(r i).val).det)=ref) :
    ref ≤ volume := by
  let Q := (quotientMatrix r c).det
  have factor (a : Fin n) : volume = ref*Complex.normSq (aeval (v a) Q) := by
    let ψ := (aeval (v a) : ℤ[X] →ₐ[ℤ] ℂ).toRingHom
    have hh := congrArg (fun M : Matrix (Fin d) (Fin d) ℤ[X] => ψ M.det) (alternant_factor r c)
    rw [Matrix.det_mul,map_mul,RingHom.map_det ψ (Matrix.of _),RingHom.map_det ψ (vandermonde _)] at hh
    have hM : ψ.mapMatrix (Matrix.of fun i j : Fin d => X^((r i).val*(c j).val)) =
        Matrix.of (fun i j => (v a)^((r i).val*(c j).val)) := by ext; simp [ψ]
    have hV : ψ.mapMatrix (vandermonde (nodes r)) = vandermonde (fun i => (v a)^(r i).val-1) := by
      ext i j; simp [ψ,nodes,vandermonde_apply]
    rw [hM,hV,det_vandermonde_sub] at hh
    rw [← hc a,hh,Complex.normSq_mul,hb a]
    rfl
  have lower := norm_floor hn P Q hm hd v hi hv (volume/ref) (div_pos hp hr) (fun i => by
    apply (eq_div_iff hr.ne').mpr
    rw [mul_comm,← factor])
  simpa using (le_div_iff₀ hr).mp lower
end PrimeFourier
