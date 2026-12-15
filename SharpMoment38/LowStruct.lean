module

public import SharpMoment38.LowAlg

/-!
# Structure of the frame tensor in the low-energy case

A tensor with the symmetries of the frame tensor whose diagonal block is
`F_(ab,ab) = 1/3 + z kₐ k_b` and whose mixed slices are multiples of `k`
equals the parametrized tensor `Fp`.
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset ComplexConjugate

/-- The vector `k = (k₀, k₁, -k₀ - k₁)`. -/
def Kv (k0 k1 : ℂ) : Fin 3 → ℂ := ![k0, k1, -k0 - k1]

set_option maxHeartbeats 4000000 in
lemma tensor_struct (F : Tens) (z k0 k1 : ℂ) (hk0 : conj k0 = k0) (hk1 : conj k1 = k1)
    (x0 x1 x2 y0 y1 y2 v0 v1 v2 : ℂ)
    (hsym1 : ∀ a b c d, F a b c d = F b a c d) (hsym2 : ∀ a b c d, F a b c d = F a b d c)
    (hconj : ∀ a b c d, F c d a b = conj (F a b c d))
    (hG : ∀ a b, F a b a b = 1 / 3 + z * Kv k0 k1 a * Kv k0 k1 b)
    (hx0 : F 1 1 2 2 = x0) (hx1 : F 0 0 2 2 = x1) (hx2 : F 0 0 1 1 = x2)
    (hy0 : F 0 0 1 2 = y0) (hy1 : F 1 1 0 2 = y1) (hy2 : F 2 2 0 1 = y2)
    (hv0 : ∀ j, F 1 j 2 j = v0 * Kv k0 k1 j) (hv1 : ∀ j, F 0 j 2 j = v1 * Kv k0 k1 j)
    (hv2 : ∀ j, F 0 j 1 j = v2 * Kv k0 k1 j) :
    F = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) := by
  have e0000 : F 0 0 0 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 0 0 0 := by
    rw [hG 0 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0001 : F 0 0 0 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 0 0 1 := by
    rw [hsym2 0 0 0 1, hv2 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0002 : F 0 0 0 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 0 0 2 := by
    rw [hsym2 0 0 0 2, hv1 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0010 : F 0 0 1 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 0 1 0 := by
    rw [hv2 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0011 : F 0 0 1 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 0 1 1 := by
    rw [hx2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0012 : F 0 0 1 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 0 1 2 := by
    rw [hy0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0020 : F 0 0 2 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 0 2 0 := by
    rw [hv1 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0021 : F 0 0 2 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 0 2 1 := by
    rw [hsym2 0 0 2 1, hy0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0022 : F 0 0 2 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 0 2 2 := by
    rw [hx1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0100 : F 0 1 0 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 1 0 0 := by
    rw [hsym1 0 1 0 0, hconj 0 0 1 0, hv2 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0101 : F 0 1 0 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 1 0 1 := by
    rw [hG 0 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0102 : F 0 1 0 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 1 0 2 := by
    rw [hsym1 0 1 0 2, hsym2 1 0 0 2, hv0 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0110 : F 0 1 1 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 1 1 0 := by
    rw [hsym2 0 1 1 0, hG 0 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0111 : F 0 1 1 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 1 1 1 := by
    rw [hv2 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0112 : F 0 1 1 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 1 1 2 := by
    rw [hsym2 0 1 1 2, hv1 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0120 : F 0 1 2 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 1 2 0 := by
    rw [hsym1 0 1 2 0, hv0 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0121 : F 0 1 2 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 1 2 1 := by
    rw [hv1 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0122 : F 0 1 2 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 1 2 2 := by
    rw [hconj 2 2 0 1, hy2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0200 : F 0 2 0 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 2 0 0 := by
    rw [hsym1 0 2 0 0, hconj 0 0 2 0, hv1 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0201 : F 0 2 0 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 2 0 1 := by
    rw [hsym1 0 2 0 1, hsym2 2 0 0 1, hconj 1 0 2 0, hv0 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0202 : F 0 2 0 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 2 0 2 := by
    rw [hG 0 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0210 : F 0 2 1 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 2 1 0 := by
    rw [hsym1 0 2 1 0, hconj 1 0 2 0, hv0 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0211 : F 0 2 1 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 2 1 1 := by
    rw [hconj 1 1 0 2, hy1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0212 : F 0 2 1 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 2 1 2 := by
    rw [hv2 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0220 : F 0 2 2 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 2 2 0 := by
    rw [hsym2 0 2 2 0, hG 0 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0221 : F 0 2 2 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 2 2 1 := by
    rw [hsym2 0 2 2 1, hv2 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e0222 : F 0 2 2 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 0 2 2 2 := by
    rw [hv1 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1000 : F 1 0 0 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 0 0 0 := by
    rw [hconj 0 0 1 0, hv2 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1001 : F 1 0 0 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 0 0 1 := by
    rw [hsym2 1 0 0 1, hG 1 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1002 : F 1 0 0 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 0 0 2 := by
    rw [hsym2 1 0 0 2, hv0 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1010 : F 1 0 1 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 0 1 0 := by
    rw [hG 1 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1011 : F 1 0 1 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 0 1 1 := by
    rw [hsym1 1 0 1 1, hv2 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1012 : F 1 0 1 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 0 1 2 := by
    rw [hsym1 1 0 1 2, hsym2 0 1 1 2, hv1 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1020 : F 1 0 2 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 0 2 0 := by
    rw [hv0 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1021 : F 1 0 2 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 0 2 1 := by
    rw [hsym1 1 0 2 1, hv1 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1022 : F 1 0 2 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 0 2 2 := by
    rw [hsym1 1 0 2 2, hconj 2 2 0 1, hy2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1100 : F 1 1 0 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 1 0 0 := by
    rw [hconj 0 0 1 1, hx2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1101 : F 1 1 0 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 1 0 1 := by
    rw [hconj 0 1 1 1, hv2 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1102 : F 1 1 0 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 1 0 2 := by
    rw [hy1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1110 : F 1 1 1 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 1 1 0 := by
    rw [hsym2 1 1 1 0, hconj 0 1 1 1, hv2 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1111 : F 1 1 1 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 1 1 1 := by
    rw [hG 1 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1112 : F 1 1 1 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 1 1 2 := by
    rw [hsym2 1 1 1 2, hv0 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1120 : F 1 1 2 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 1 2 0 := by
    rw [hsym2 1 1 2 0, hy1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1121 : F 1 1 2 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 1 2 1 := by
    rw [hv0 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1122 : F 1 1 2 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 1 2 2 := by
    rw [hx0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1200 : F 1 2 0 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 2 0 0 := by
    rw [hconj 0 0 1 2, hy0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1201 : F 1 2 0 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 2 0 1 := by
    rw [hsym1 1 2 0 1, hconj 0 1 2 1, hv1 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1202 : F 1 2 0 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 2 0 2 := by
    rw [hconj 0 2 1 2, hv2 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1210 : F 1 2 1 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 2 1 0 := by
    rw [hsym1 1 2 1 0, hsym2 2 1 1 0, hconj 0 1 2 1, hv1 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1211 : F 1 2 1 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 2 1 1 := by
    rw [hsym1 1 2 1 1, hconj 1 1 2 1, hv0 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1212 : F 1 2 1 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 2 1 2 := by
    rw [hG 1 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1220 : F 1 2 2 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 2 2 0 := by
    rw [hsym2 1 2 2 0, hconj 0 2 1 2, hv2 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1221 : F 1 2 2 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 2 2 1 := by
    rw [hsym2 1 2 2 1, hG 1 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e1222 : F 1 2 2 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 1 2 2 2 := by
    rw [hv0 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2000 : F 2 0 0 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 0 0 0 := by
    rw [hconj 0 0 2 0, hv1 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2001 : F 2 0 0 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 0 0 1 := by
    rw [hsym2 2 0 0 1, hconj 1 0 2 0, hv0 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2002 : F 2 0 0 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 0 0 2 := by
    rw [hsym2 2 0 0 2, hG 2 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2010 : F 2 0 1 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 0 1 0 := by
    rw [hconj 1 0 2 0, hv0 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2011 : F 2 0 1 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 0 1 1 := by
    rw [hsym1 2 0 1 1, hconj 1 1 0 2, hy1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2012 : F 2 0 1 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 0 1 2 := by
    rw [hsym1 2 0 1 2, hv2 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2020 : F 2 0 2 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 0 2 0 := by
    rw [hG 2 0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2021 : F 2 0 2 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 0 2 1 := by
    rw [hsym1 2 0 2 1, hsym2 0 2 2 1, hv2 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2022 : F 2 0 2 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 0 2 2 := by
    rw [hsym1 2 0 2 2, hv1 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2100 : F 2 1 0 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 1 0 0 := by
    rw [hsym1 2 1 0 0, hconj 0 0 1 2, hy0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2101 : F 2 1 0 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 1 0 1 := by
    rw [hconj 0 1 2 1, hv1 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2102 : F 2 1 0 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 1 0 2 := by
    rw [hsym1 2 1 0 2, hconj 0 2 1 2, hv2 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2110 : F 2 1 1 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 1 1 0 := by
    rw [hsym2 2 1 1 0, hconj 0 1 2 1, hv1 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2111 : F 2 1 1 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 1 1 1 := by
    rw [hconj 1 1 2 1, hv0 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2112 : F 2 1 1 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 1 1 2 := by
    rw [hsym2 2 1 1 2, hG 2 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2120 : F 2 1 2 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 1 2 0 := by
    rw [hsym1 2 1 2 0, hsym2 1 2 2 0, hconj 0 2 1 2, hv2 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2121 : F 2 1 2 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 1 2 1 := by
    rw [hG 2 1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2122 : F 2 1 2 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 1 2 2 := by
    rw [hsym1 2 1 2 2, hv0 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2200 : F 2 2 0 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 2 0 0 := by
    rw [hconj 0 0 2 2, hx1]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2201 : F 2 2 0 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 2 0 1 := by
    rw [hy2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2202 : F 2 2 0 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 2 0 2 := by
    rw [hconj 0 2 2 2, hv1 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2210 : F 2 2 1 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 2 1 0 := by
    rw [hsym2 2 2 1 0, hy2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2211 : F 2 2 1 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 2 1 1 := by
    rw [hconj 1 1 2 2, hx0]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2212 : F 2 2 1 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 2 1 2 := by
    rw [hconj 1 2 2 2, hv0 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2220 : F 2 2 2 0 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 2 2 0 := by
    rw [hsym2 2 2 2 0, hconj 0 2 2 2, hv1 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2221 : F 2 2 2 1 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 2 2 1 := by
    rw [hsym2 2 2 2 1, hconj 1 2 2 2, hv0 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  have e2222 : F 2 2 2 2 = Fp z k0 k1 x0 x1 x2 (conj x0) (conj x1) (conj x2) y0 y1 y2 (conj y0) (conj y1) (conj y2) v0 v1 v2 (conj v0) (conj v1) (conj v2) 2 2 2 2 := by
    rw [hG 2 2]
    simp only [Fp, F0t, Rt, Kv, map_mul, map_neg, map_add, map_sub, hk0, hk1, Matrix.cons_val] <;> ring
  funext a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> assumption

end SharpMoment38
