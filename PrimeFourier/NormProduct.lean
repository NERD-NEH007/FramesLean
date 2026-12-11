import PrimeFourier.Alternant

namespace PrimeFourier
open Matrix Polynomial

/-- Multiplication by q in the monomial basis modulo a monic polynomial has integral
determinant. Evaluation at the distinct roots conjugates this matrix to a diagonal. -/
theorem integer_product {d : ℕ} (P q : ℤ[X]) (hm : P.Monic) (hd : P.natDegree=d)
    (v : Fin d → ℂ) (hi : Function.Injective v) (hv : ∀ i, aeval (v i) P=0) :
    ∃ n : ℤ, (n:ℂ)=∏ i, aeval (v i) q := by
  let b (j : Fin d) := (q*X^j.val)%ₘP
  let B : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => (b j).coeff i.val
  let V := vandermonde v
  let φ := Int.castRingHom ℂ
  have eq : V*(B.map φ)=diagonal (fun i => aeval (v i) q)*V := by
    ext i j
    rw [Matrix.mul_apply,Matrix.diagonal_mul]
    change (∑ k : Fin d, v i^k.val * ((b j).coeff k.val : ℂ)) = aeval (v i) q * v i^j.val
    have he : aeval (v i) (b j)=aeval (v i) q * v i^j.val := by
      unfold b
      rw [aeval_modByMonic_eq_self_of_root (hv i)]
      simp
    rw [← he]
    have hdeg : (b j).natDegree<d := by
      refine lt_of_lt_of_eq (natDegree_modByMonic_lt _ hm ?_) hd
      intro h; rw [h,natDegree_one] at hd; have := j.isLt; omega
    rw [← eval_map_algebraMap,eval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le hdeg),
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by rw [coeff_map]; exact mul_comm _ _
  have he := congrArg Matrix.det eq
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,mul_comm (∏ i,_) V.det] at he
  refine ⟨B.det,?_⟩
  exact (φ.map_det B).trans (mul_left_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr hi) he)

/-- If all conjugate absolute values agree, their common squared value is at least one
as soon as it is nonzero. -/
theorem norm_floor {d : ℕ} (hd0 : 0<d) (P q : ℤ[X]) (hm : P.Monic) (hd : P.natDegree=d)
    (v : Fin d → ℂ) (hi : Function.Injective v) (hv : ∀ i, aeval (v i) P=0)
    (s : ℝ) (hs : 0<s) (h : ∀ i, Complex.normSq (aeval (v i) q)=s) : 1≤s := by
  obtain ⟨n,hn⟩ := integer_product P q hm hd v hi hv
  have he := congrArg Complex.normSq hn
  simp only [Complex.normSq_intCast,map_prod,h,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  have hn0 : n≠0 := by rintro rfl; simp only [Int.cast_zero,zero_mul] at he; exact (pow_pos hs d).ne' he.symm
  have hz : (1:ℤ)≤n*n := by nlinarith [sq_nonneg (n-1),sq_nonneg (n+1),sq_pos_of_ne_zero hn0]
  have hr : (1:ℝ)≤s^d := by rw [← he]; exact_mod_cast hz
  by_contra! small
  exact (not_le_of_gt (pow_lt_one₀ hs.le small hd0.ne')) hr
end PrimeFourier
