module

public import SharpMoment38.Tensor

/-!
# Polynomial identities for the low-energy case

The frame tensor is written as `F = F₀ + R`, where `F₀` keeps the entries with
`{a,b} = {c,d}` and `R` is parametrized by `x_c`, `y_a`, `v_c` (and their conjugates,
here independent variables `xb`, `yb`, `vb`).  The identities below were found and checked
with a computer algebra system and are verified here by `linear_combination`, modulo the
relations `k₀² + k₁² + k₂² = 1` (with `k₂ = -k₀ - k₁`) and `s₂² = 2`.
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `Tt A A A` is invariant under reordering its three factors. -/
lemma Tt_red (A : Tens) : Tt A A A = 6 * ∑ τ, ∑ ρ, ∑ π, sg τ * sg ρ * sg π *
    A 0 (pm τ 0) (pm ρ 0) (pm π 0) * A 1 (pm τ 1) (pm ρ 1) (pm π 1) *
      A 2 (pm τ 2) (pm ρ 2) (pm π 2) := by
  simp only [Tt, Fin.sum_univ_six, Fin.sum_univ_three, pm, sg, Matrix.cons_val]
  ring

noncomputable def F0t (z k0 k1 : ℂ) : Tens :=
  ![![![![(k0^2*z + 1/3), (0), (0)], ![(0), (0), (0)], ![(0), (0), (0)]], ![![(0), (k0*k1*z + 1/3), (0)], ![(k0*k1*z + 1/3), (0), (0)], ![(0), (0), (0)]], ![![(0), (0), (-k0^2*z - k0*k1*z + 1/3)], ![(0), (0), (0)], ![(-k0^2*z - k0*k1*z + 1/3), (0), (0)]]],
    ![![![(0), (k0*k1*z + 1/3), (0)], ![(k0*k1*z + 1/3), (0), (0)], ![(0), (0), (0)]], ![![(0), (0), (0)], ![(0), (k1^2*z + 1/3), (0)], ![(0), (0), (0)]], ![![(0), (0), (0)], ![(0), (0), (-k0*k1*z - k1^2*z + 1/3)], ![(0), (-k0*k1*z - k1^2*z + 1/3), (0)]]],
    ![![![(0), (0), (-k0^2*z - k0*k1*z + 1/3)], ![(0), (0), (0)], ![(-k0^2*z - k0*k1*z + 1/3), (0), (0)]], ![![(0), (0), (0)], ![(0), (0), (-k0*k1*z - k1^2*z + 1/3)], ![(0), (-k0*k1*z - k1^2*z + 1/3), (0)]], ![![(0), (0), (0)], ![(0), (0), (0)], ![(0), (0), (k0^2*z + 2*k0*k1*z + k1^2*z + 1/3)]]]]

noncomputable def Rt (k0 k1 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 : ℂ) : Tens :=
  ![![![![(0), (k0*v2), (k0*v1)], ![(k0*v2), (x2), (y0)], ![(k0*v1), (y0), (x1)]], ![![(k0*vb2), (0), (k0*v0)], ![(0), (k1*v2), (k1*v1)], ![(k0*v0), (k1*v1), (yb2)]], ![![(k0*vb1), (k0*vb0), (0)], ![(k0*vb0), (yb1), (-k0*v2 - k1*v2)], ![(0), (-k0*v2 - k1*v2), (-k0*v1 - k1*v1)]]],
    ![![![(k0*vb2), (0), (k0*v0)], ![(0), (k1*v2), (k1*v1)], ![(k0*v0), (k1*v1), (yb2)]], ![![(xb2), (k1*vb2), (y1)], ![(k1*vb2), (0), (k1*v0)], ![(y1), (k1*v0), (x0)]], ![![(yb0), (k1*vb1), (-k0*vb2 - k1*vb2)], ![(k1*vb1), (k1*vb0), (0)], ![(-k0*vb2 - k1*vb2), (0), (-k0*v0 - k1*v0)]]],
    ![![![(k0*vb1), (k0*vb0), (0)], ![(k0*vb0), (yb1), (-k0*v2 - k1*v2)], ![(0), (-k0*v2 - k1*v2), (-k0*v1 - k1*v1)]], ![![(yb0), (k1*vb1), (-k0*vb2 - k1*vb2)], ![(k1*vb1), (k1*vb0), (0)], ![(-k0*vb2 - k1*vb2), (0), (-k0*v0 - k1*v0)]], ![![(xb1), (y2), (-k0*vb1 - k1*vb1)], ![(y2), (xb0), (-k0*vb0 - k1*vb0)], ![(-k0*vb1 - k1*vb1), (-k0*vb0 - k1*vb0), (0)]]]]

noncomputable def Fp (z k0 k1 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 : ℂ) : Tens := fun a b c d =>
  F0t z k0 k1 a b c d + Rt k0 k1 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 a b c d

noncomputable def Rp (k0 k1 s2 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![(0), (x2), (x1), (k0*s2*v2), (k0*s2*v1), (s2*y0);
    (xb2), (0), (x0), (k1*s2*vb2), (s2*y1), (k1*s2*v0);
    (xb1), (xb0), (0), (s2*y2), (-k0*s2*vb1 - k1*s2*vb1), (-k0*s2*vb0 - k1*s2*vb0);
    (k0*s2*vb2), (k1*s2*v2), (s2*yb2), (0), (2*k0*v0), (2*k1*v1);
    (k0*s2*vb1), (s2*yb1), (-k0*s2*v1 - k1*s2*v1), (2*k0*vb0), (0), (-2*k0*v2 - 2*k1*v2);
    (s2*yb0), (k1*s2*vb0), (-k0*s2*v0 - k1*s2*v0), (2*k1*vb1), (-2*k0*vb2 - 2*k1*vb2), (0)]

noncomputable def Wp (k0 k1 s2 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 : ℂ) : Matrix (Fin 7) (Fin 7) ℂ :=
  !![(0), (x2), (k0*vb0), (y0), (yb1), (k1*v1), (v2);
    (xb2), (0), (yb0), (k0*v0), (k1*vb1), (y1), (vb2);
    (k0*v0), (y0), (0), (x1), (-k0*v2 - k1*v2), (yb2), (v1);
    (yb0), (k0*vb0), (xb1), (0), (y2), (-k0*vb2 - k1*vb2), (vb1);
    (y1), (k1*v1), (-k0*vb2 - k1*vb2), (yb2), (0), (x0), (v0);
    (k1*vb1), (yb1), (y2), (-k0*v2 - k1*v2), (xb0), (0), (vb0);
    (vb2), (v2), (vb1), (v1), (vb0), (v0), (0)]

noncomputable def tr3 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℂ := ∑ i, ∑ j, ∑ l, M i j * M j l * M l i

noncomputable def Qf (z k0 k1 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 : ℂ) : ℂ :=
  -96*k0^4*v0*vb0*z - 96*k0^4*v2*vb2*z - 384*k0^3*k1*v2*vb2*z - 576*k0^2*k1^2*v2*vb2*z + 48*k0^2*v0*vb0*z + 16*k0^2*v0*vb0 + 48*k0^2*v2*vb2*z + 16*k0^2*v2*vb2 + 6*k0^2*x0*xb0*z + 6*k0^2*x2*xb2*z + 24*k0^2*y0*yb0*z + 24*k0^2*y2*yb2*z - 384*k0*k1^3*v2*vb2*z + 96*k0*k1*v2*vb2*z + 32*k0*k1*v2*vb2 + 12*k0*k1*x2*xb2*z + 48*k0*k1*y2*yb2*z - 96*k1^4*v1*vb1*z - 96*k1^4*v2*vb2*z + 48*k1^2*v1*vb1*z + 16*k1^2*v1*vb1 + 48*k1^2*v2*vb2*z + 16*k1^2*v2*vb2 + 6*k1^2*x1*xb1*z + 6*k1^2*x2*xb2*z + 24*k1^2*y1*yb1*z + 24*k1^2*y2*yb2*z + 4*v0*vb0 + 4*v1*vb1 + 4*v2*vb2 + 2*x0*xb0 + 2*x1*xb1 + 2*x2*xb2 - 12*y0*yb0*z + 8*y0*yb0 - 12*y1*yb1*z + 8*y1*yb1 - 12*y2*yb2*z + 8*y2*yb2

noncomputable def ssq (k0 k1 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 : ℂ) : ℂ :=
  4*k0^2*v0*vb0 + 4*k0^2*v2*vb2 + 8*k0*k1*v2*vb2 + 4*k1^2*v1*vb1 + 4*k1^2*v2*vb2 + 4*v0*vb0 + 4*v1*vb1 + 4*v2*vb2 + 2*x0*xb0 + 2*x1*xb1 + 2*x2*xb2 + 4*y0*yb0 + 4*y1*yb1 + 4*y2*yb2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y_ident (z k0 k1 s2 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 : ℂ) (hg : k0 ^ 2 + k1 ^ 2 + (k0 + k1) ^ 2 = 1) (hs : s2 ^ 2 = 2) :
    Tt (Fp z k0 k1 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2) (Fp z k0 k1 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2) (Fp z k0 k1 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2) =
      64 / 27 + (9 * z - 2) ^ 2 / 54 + 66 * z ^ 3 * (k0 * k1 * (-k0 - k1)) ^ 2 +
      Qf z k0 k1 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 + 2 * tr3 (Rp k0 k1 s2 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2) + 2 * tr3 (Wp k0 k1 s2 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2) := by
  rw [Tt_red]
  simp only [Fp, F0t, Rt, Rp, Wp, tr3, Qf, Fin.sum_univ_six, Fin.sum_univ_seven,
    Fin.sum_univ_three, pm, sg, Matrix.of_apply, Matrix.cons_val]
  linear_combination (48*k0^2*v0*vb0*z + 48*k0^2*v2*vb2*z + 3*k0^2*z^2 + 96*k0*k1*v2*vb2*z + 3*k0*k1*z^2 + 18*k0*s2^2*v0*v2*vb1 + 18*k0*s2^2*v1*vb0*vb2 - 36*k0*v0*v2*vb1 - 36*k0*v1*vb0*vb2 + 48*k1^2*v1*vb1*z + 48*k1^2*v2*vb2*z + 3*k1^2*z^2 + 3*s2^2*v0^2*xb0 + 6*s2^2*v0*v1*y2 + 6*s2^2*v0*vb2*yb1 + 6*s2^2*v2*vb0*y1 + 3*s2^2*vb0^2*x0 + 6*s2^2*vb0*vb1*yb2 + 4*v0*vb0 + 6*v1^2*xb1 + 12*v1*v2*yb0 + 4*v1*vb1 + 6*v2^2*xb2 + 4*v2*vb2 + 6*vb1^2*x1 + 12*vb1*vb2*y0 + 6*vb2^2*x2 - 12*y0*yb0*z - 12*y1*yb1*z - 12*y2*yb2*z + 3*z^2/2 - 2*z/3) * hg + (-36*k0^3*v0*v2*vb1 - 36*k0^3*v1*vb0*vb2 - 6*k0^2*v0^2*xb0 - 12*k0^2*v0*vb2*yb1 + 6*k0^2*v1^2*xb1 + 12*k0^2*v1*v2*yb0 - 12*k0^2*v2*vb0*y1 - 6*k0^2*vb0^2*x0 + 6*k0^2*vb1^2*x1 + 12*k0^2*vb1*vb2*y0 + 12*k0*k1*v0*v1*y2 - 12*k0*k1*v0*vb2*yb1 + 6*k0*k1*v1^2*xb1 - 6*k0*k1*v2^2*xb2 - 12*k0*k1*v2*vb0*y1 + 12*k0*k1*vb0*vb1*yb2 + 6*k0*k1*vb1^2*x1 - 6*k0*k1*vb2^2*x2 + 18*k0*v0*v2*vb1 + 6*k0*v0*xb1*y0 + 18*k0*v1*vb0*vb2 + 6*k0*v1*xb0*y1 - 6*k0*v1*xb2*yb1 - 6*k0*v2*xb1*yb2 + 6*k0*vb0*x1*yb0 + 6*k0*vb1*x0*yb1 - 6*k0*vb1*x2*y1 - 6*k0*vb2*x1*y2 - 6*k1*v0*x2*yb0 + 6*k1*v0*xb1*y0 + 6*k1*v1*xb0*y1 - 6*k1*v2*x0*y2 + 6*k1*vb0*x1*yb0 - 6*k1*vb0*xb2*y0 + 6*k1*vb1*x0*yb1 - 6*k1*vb2*xb0*yb2 + 3*v0^2*xb0 + 6*v0*v1*y2 + 6*v0*vb2*yb1 + 6*v2*vb0*y1 + 3*vb0^2*x0 + 6*vb0*vb1*yb2) * hs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma E_ident (z k0 k1 s2 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 : ℂ) (hg : k0 ^ 2 + k1 ^ 2 + (k0 + k1) ^ 2 = 1) :
    ∑ a, ∑ b, ∑ c, ∑ d, (Fp z k0 k1 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2) a b c d * (Fp z k0 k1 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2) c d a b =
      43 / 27 + 3 / 2 * (z - 2 / 9) ^ 2 + ssq k0 k1 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 := by
  simp only [Fp, F0t, Rt, ssq, Fin.sum_univ_three, Matrix.cons_val]
  linear_combination (3*k0^2*z^2 + 3*k0*k1*z^2 + 3*k1^2*z^2 + 4*v0*vb0 + 4*v1*vb1 + 4*v2*vb2 + 3*z^2/2 - 2*z/3) * hg

set_option maxRecDepth 100000 in
lemma Rp_frob (z k0 k1 s2 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 : ℂ) (hg : k0 ^ 2 + k1 ^ 2 + (k0 + k1) ^ 2 = 1) (hs : s2 ^ 2 = 2) :
    ∑ i, ∑ j, Rp k0 k1 s2 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 i j * Rp k0 k1 s2 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 j i = ssq k0 k1 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 := by
  simp only [Rp, ssq, Fin.sum_univ_six, Matrix.of_apply, Matrix.cons_val]
  linear_combination (2*s2^2*v0*vb0 + s2^2*v1*vb1 + s2^2*v2*vb2 + 2*v1*vb1 + 2*v2*vb2) * hg + (-2*k0^2*v0*vb0 + 2*k0^2*v1*vb1 + 2*k0*k1*v1*vb1 - 2*k0*k1*v2*vb2 + 2*v0*vb0 + v1*vb1 + v2*vb2 + 2*y0*yb0 + 2*y1*yb1 + 2*y2*yb2) * hs

set_option maxRecDepth 100000 in
lemma Wp_frob (z k0 k1 s2 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 : ℂ) (hg : k0 ^ 2 + k1 ^ 2 + (k0 + k1) ^ 2 = 1) (hs : s2 ^ 2 = 2) :
    ∑ i, ∑ j, Wp k0 k1 s2 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 i j * Wp k0 k1 s2 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 j i = ssq k0 k1 x0 x1 x2 xb0 xb1 xb2 y0 y1 y2 yb0 yb1 yb2 v0 v1 v2 vb0 vb1 vb2 := by
  simp only [Wp, ssq, Fin.sum_univ_seven, Matrix.of_apply, Matrix.cons_val]
  linear_combination (0) * hg + (0) * hs

end SharpMoment38
