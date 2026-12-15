module

public import SharpMoment39.Deletion

/-!
# Ten equiangular vectors in `ℂ³` do not exist (Gerzon's bound, the case needed)

If `x₀, …, x₉ ∈ ℂ³` have `‖xᵢ‖² = a` and `|⟨xᵢ, xⱼ⟩|² = b` for `i ≠ j` with `0 ≤ b < a²`,
the ten rank-one Hermitian matrices `xᵢxᵢ*` lie in a real space of dimension `9`, so some
nontrivial real combination `∑ gᵢ xᵢxᵢ*` vanishes.  Its squared Frobenius norm is
`∑ᵢⱼ gᵢ gⱼ |⟨xᵢ, xⱼ⟩|² = (a² - b) ∑ gᵢ² + b (∑ gᵢ)² > 0`, a contradiction.
-/

@[expose] public section

namespace SharpMoment39

open Matrix Finset ComplexConjugate SharpMoment38

/-- Nine real coordinates of a `3 × 3` matrix (enough for a Hermitian one). -/
def coord9 (z : Fin 3 → Fin 3 → ℂ) : Fin 9 → ℝ :=
  ![(z 0 0).re, (z 1 1).re, (z 2 2).re, (z 0 1).re, (z 0 1).im, (z 0 2).re, (z 0 2).im,
    (z 1 2).re, (z 1 2).im]

/-- `xxᵀ*` entrywise. -/
def outer (x : Fin 3 → ℂ) : Fin 3 → Fin 3 → ℂ := fun r s => x r * conj (x s)

lemma outer_diag_im (x : Fin 3 → ℂ) (r : Fin 3) : (outer x r r).im = 0 := by
  simp [outer, Complex.mul_conj]

lemma outer_conj (x : Fin 3 → ℂ) (r s : Fin 3) : conj (outer x r s) = outer x s r := by
  simp [outer, mul_comm]

lemma sum_outer_conj {n : ℕ} (g : Fin n → ℝ) (x : Fin n → Fin 3 → ℂ) (r s : Fin 3) :
    conj (∑ i, (g i : ℂ) * outer (x i) r s) = ∑ i, (g i : ℂ) * outer (x i) s r := by
  simp [map_sum, outer_conj, Complex.conj_ofReal]

theorem no_ten_equiangular (x : Fin 10 → Fin 3 → ℂ) (a b : ℝ) (hb : 0 ≤ b) (hab : b < a ^ 2)
    (hn : ∀ i, nsq (x i) = a) (ho : ∀ i j, i ≠ j → hh (x i) (x j) = b) : False := by
  set v : Fin 10 → (Fin 9 → ℝ) := fun i => coord9 (outer (x i)) with hv
  have hnli : ¬ LinearIndependent ℝ v := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hnli
  have hk : ∀ k : Fin 9, ∑ i, g i * coord9 (outer (x i)) k = 0 := by
    intro k
    have := congrFun hg k
    simpa [Finset.sum_apply, hv] using this
  set Z : Fin 3 → Fin 3 → ℂ := fun r s => ∑ i, (g i : ℂ) * outer (x i) r s with hZ
  have hre : ∀ r s, (Z r s).re = ∑ i, g i * (outer (x i) r s).re := by
    intro r s; simp [hZ, Complex.re_sum]
  have him : ∀ r s, (Z r s).im = ∑ i, g i * (outer (x i) r s).im := by
    intro r s; simp [hZ, Complex.im_sum]
  have hdiag : ∀ r, Z r r = 0 := by
    intro r
    apply Complex.ext
    · rw [hre]
      fin_cases r
      · exact hk 0
      · exact hk 1
      · exact hk 2
    · rw [him]; simp [outer_diag_im]
  have hup : ∀ r s : Fin 3, r < s → Z r s = 0 := by
    intro r s hrs
    fin_cases r <;> fin_cases s <;> simp at hrs <;> apply Complex.ext <;>
      first
      | (rw [hre]; first | exact hk 3 | exact hk 5 | exact hk 7)
      | (rw [him]; first | exact hk 4 | exact hk 6 | exact hk 8)
  have hall : ∀ r s, Z r s = 0 := by
    intro r s
    rcases lt_trichotomy r s with h | h | h
    · exact hup r s h
    · subst h; exact hdiag r
    · have h2 : (∑ i, (g i : ℂ) * outer (x i) s r) = 0 := hup s r h
      have e := sum_outer_conj g x s r
      rw [h2, map_zero] at e
      exact e.symm
  -- the squared Frobenius norm of `Z`
  have hfro : (0 : ℂ) = ∑ i, ∑ j, (g i : ℂ) * g j * (hh (x i) (x j) : ℂ) := by
    have h0 : ∑ r, ∑ s, Z r s * conj (Z r s) = 0 := by simp [hall]
    rw [← h0]
    have ehh : ∀ i j, (hh (x i) (x j) : ℂ) =
        ∑ r, ∑ s, outer (x i) r s * conj (outer (x j) r s) := by
      intro i j
      simp only [hh, ← Complex.mul_conj, ip, outer, Fin.sum_univ_three, map_add, map_mul,
        Complex.conj_conj]
      ring
    have hpt : ∀ r s, Z r s * conj (Z r s) =
        ∑ i, ∑ j, (g i : ℂ) * g j * (outer (x i) r s * conj (outer (x j) r s)) := by
      intro r s
      simp only [hZ, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [hpt, ehh, Finset.mul_sum]
    exact sum4_comm (fun r s i j => (g i : ℂ) * g j * (outer (x i) r s * conj (outer (x j) r s)))
  have hreal : (0 : ℝ) = ∑ i, ∑ j, g i * g j * hh (x i) (x j) := by
    exact_mod_cast hfro
  have hHij : ∀ i j, hh (x i) (x j) = b + if i = j then a ^ 2 - b else 0 := by
    intro i j
    by_cases h : i = j
    · subst h; rw [hh_self, hn]; simp
    · rw [ho i j h]; simp [h]
  simp only [hHij, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at hreal
  have e1 : ∑ i, ∑ j, g i * g j * b = b * (∑ i, g i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [e1] at hreal
  have hpos : 0 < ∑ i, g i * g i * (a ^ 2 - b) := by
    have : 0 < g i0 * g i0 * (a ^ 2 - b) := by
      have : 0 < g i0 * g i0 := mul_self_pos.2 hi0
      have : 0 < a ^ 2 - b := by linarith
      positivity
    exact lt_of_lt_of_le this (Finset.single_le_sum
      (f := fun i => g i * g i * (a ^ 2 - b))
      (fun i _ => mul_nonneg (mul_self_nonneg _) (by linarith)) (Finset.mem_univ i0))
  have : 0 ≤ b * (∑ i, g i) ^ 2 := mul_nonneg hb (sq_nonneg _)
  linarith

end SharpMoment39

