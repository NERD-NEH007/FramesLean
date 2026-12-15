module

public import SharpMoment39.Deletion

/-!
# Q1: the equality case at `n = 9`

A complex Parseval frame with 3 rows and 9 columns has `∑ q_T² = 1/72` exactly when its
columns are `(1/√3)·(a SIC)` up to a common unitary.

*Only if.*  Equality in the deletion argument (`deletion_eq` with the `3 × 8` bound `1/8`)
forces `‖xᵢ‖² = 1/3` and makes every whitened deletion a `3 × 8` Parseval frame with
`∑ q_T² = 1/48`, hence (`SharpMoment38.whitened_of_D4`) a whitened SIC deletion, whose
columns all have squared norm `3/8` (`whitened_norm`).  By Sherman–Morrison
(`nsq_rk1`), `3/8 = 1/3 + (3/2)|⟨xₘ, xᵢ⟩|²`, so every overlap is `1/36` and `√3 xᵢ` is a SIC.

*If.*  Every deletion of `(1/√3)·U·(a SIC)` has `w = 1/3`; its whitening is a whitened SIC
deletion, so it has moment `1/48` (`SharpMoment38.moment2_of_whitened`); the deletion
identity then gives `∑ q_T² = 1/72`.
-/

@[expose] public section

namespace SharpMoment39

open Matrix Finset ComplexConjugate SharpMoment38

lemma ip_self (a : Fin 3 → ℂ) : ip a a = (nsq a : ℂ) := by
  rw [nsq_ofReal]; simp [ip, Fin.sum_univ_three, mul_comm]

lemma ip_mulVec_self (A : Matrix (Fin 3) (Fin 3) ℂ) (a : Fin 3 → ℂ) :
    ip (A *ᵥ a) (A *ᵥ a) = ip a ((Aᴴ * A) *ᵥ a) := by
  simp only [ip, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_three, map_add, map_mul, RCLike.star_def]
  ring

lemma ip_smul (c : ℂ) (a b : Fin 3 → ℂ) : ip (c • a) (c • b) = conj c * c * ip a b := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, map_mul]
  ring

lemma nsq_unitary {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (a : Fin 3 → ℂ) : nsq (U *ᵥ a) = nsq a := by
  have h1 : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hU
    simpa [Matrix.star_eq_conjTranspose] using this
  apply Complex.ofReal_injective
  rw [← ip_self, ← ip_self, ip_mulVec_self, h1, Matrix.one_mulVec]

lemma sic_nsq {v : Fin 9 → Fin 3 → ℂ} (hv : IsSIC v) (i : Fin 9) : nsq (v i) = 1 := by
  have h := sic_self hv i
  rw [ip_self] at h
  exact_mod_cast h

/-- The columns of a Parseval whitened SIC deletion all have squared norm `3/8`. -/
theorem whitened_norm (Φ : Matrix (Fin 3) (Fin 8) ℂ) (hΦ : IsParseval Φ)
    (h : IsWhitenedSICDeletion Φ) (j : Fin 8) : nsq (cols Φ j) = 3 / 8 := by
  obtain ⟨v, hv, e, A, hcol⟩ := h
  obtain ⟨m, hm⟩ := map_eq_erase e
  set V8 : Matrix (Fin 3) (Fin 8) ℂ := Matrix.of fun r j => v (e j) r with hV8
  have hΦV : Φ = A * V8 := by
    ext r j
    have := congrFun (hcol j) r
    simp only [Matrix.mulVec, dotProduct] at this
    simp [Matrix.mul_apply, hV8, this]
  set M : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun r s => (if r = s then (3 : ℂ) else 0) - v m r * conj (v m s) with hMdef
  have hG : V8 * V8ᴴ = M := by
    ext r s
    simp only [Matrix.mul_apply, hV8, Matrix.conjTranspose_apply, Matrix.of_apply, hMdef]
    have e1 : ∑ j, v (e j) r * star (v (e j) s) =
        ∑ x ∈ Finset.univ.map e, v x r * conj (v x s) := by
      rw [Finset.sum_map]; rfl
    rw [e1, hm, Finset.sum_erase_eq_sub (Finset.mem_univ m), sic_frame hv]
  have hMN : M * (Aᴴ * A) = 1 := by
    have h1 : A * (M * Aᴴ) = 1 := by
      have := hΦ
      rw [IsParseval, hΦV, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A,
        hG] at this
      rw [← Matrix.mul_assoc]; exact this
    have h2 := mul_eq_one_comm.1 h1
    rw [Matrix.mul_assoc] at h2
    exact h2
  -- the column `j` is `A vₖ` with `k ≠ m`
  set k := e j with hk
  have hkm : k ≠ m := by
    have : k ∈ Finset.univ.map e := Finset.mem_map_of_mem e (Finset.mem_univ j)
    rw [hm] at this
    exact (Finset.mem_erase.1 this).1
  set y : Fin 3 → ℂ := (Aᴴ * A) *ᵥ v k with hy
  have hMy : M *ᵥ y = v k := by
    rw [hy, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
  obtain ⟨P, hP⟩ : ∃ P, P = ip (v m) y := ⟨_, rfl⟩
  have hE : (fun r => 3 * y r - v m r * P) = v k := by
    rw [← hMy]
    funext r
    rw [hP]
    fin_cases r <;> simp [hMdef, Matrix.mulVec, dotProduct, ip, Fin.sum_univ_three] <;> ring
  have hmm := sic_self hv m
  have hkk := sic_self hv k
  have hP2 : ip (v m) (v k) = 2 * P := by
    rw [← hE]
    simp only [ip, Fin.sum_univ_three] at hP hmm ⊢
    linear_combination (-3) * hP - P * hmm
  have hQ : 3 * ip (v k) y = 1 + ip (v k) (v m) * P := by
    have e2 : ip (v k) (fun r => 3 * y r - v m r * P) = 3 * ip (v k) y - ip (v k) (v m) * P := by
      simp only [ip, Fin.sum_univ_three]
      ring
    rw [hE] at e2
    rw [hkk] at e2
    linear_combination -e2
  have hov := sic_off hv hkm
  have hsw := ip_mul_ip_swap (v k) (v m)
  have hQ' : ip (v k) y = 3 / 8 := by
    have : ip (v k) (v m) * P = (Complex.normSq (ip (v k) (v m)) : ℂ) / 2 := by
      rw [← hsw, hP2]; ring
    rw [this, hov] at hQ
    push_cast at hQ
    linear_combination hQ / 3
  have hcolj : cols Φ j = A *ᵥ v k := hcol j
  apply Complex.ofReal_injective
  rw [hcolj, ← ip_self, ip_mulVec_self, ← hy, hQ']
  push_cast; ring

/-- Only if: equality at `n = 9` gives a scaled SIC. -/
theorem scaledSIC_of_moment (Φ : Matrix (Fin 3) (Fin 9) ℂ) (hΦ : IsParseval Φ)
    (h72 : moment2 Φ = 1 / 72) : IsScaledSIC Φ := by
  have hx := (isParseval_cols_iff Φ).1 hΦ
  set x := cols Φ with hxdef
  have hD : D4 x = 1 / 12 := by
    have := six_mul_moment2 Φ; rw [h72] at this; rw [hxdef, ← this]; norm_num
  have heq := deletion_eq (N := 8) (by norm_num) (1 / 8) (by norm_num)
    (fun Φ hΦ => D4_ge Φ hΦ) hx (by rw [hD]; norm_num)
  -- every overlap is `1/36`
  have hov : ∀ m i : Fin 9, i ≠ m → hh (x m) (x i) = 1 / 36 := by
    intro m i him
    obtain ⟨hwm, t, hT, hDt, hrel⟩ := heq m
    have hwi := (heq i).1
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq him
    set Φ' : Matrix (Fin 3) (Fin 8) ℂ :=
      Matrix.of fun r j => (rk1 t (x m) *ᵥ x (m.succAbove j)) r with hΦ'
    have hc' : cols Φ' = fun j => rk1 t (x m) *ᵥ x (m.succAbove j) := by
      funext j r; simp [cols, hΦ']
    have hP' : IsParseval Φ' := (isParseval_cols_iff _).2 (by rw [hc']; exact hT)
    have hW := whitened_of_D4 Φ' hP' (by rw [hc']; exact hDt)
    have hn := whitened_norm Φ' hP' hW j
    rw [hc'] at hn
    simp only at hn
    rw [nsq_rk1] at hn
    rw [hwm] at hrel hn
    rw [hwi] at hn
    norm_num at hrel hn
    nlinarith [hh_nonneg (x m) (x (m.succAbove j))]
  have hw : ∀ i, nsq (x i) = 1 / 3 := fun i => by rw [(heq i).1]; norm_num
  have hs3 : ((Real.sqrt 3 : ℂ)) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  have hc3 : conj (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨fun i => (Real.sqrt 3 : ℂ) • x i, ⟨?_, ?_⟩, 1, one_mem _, ?_⟩
  · intro i
    rw [dot_eq_ip, ip_smul, hc3, ip_self, hw i]
    push_cast; norm_num
  · intro i j hij
    rw [dot_eq_ip, ip_smul, hc3, map_mul, Complex.normSq_ofNat]
    have := hov i j (Ne.symm hij)
    simp only [hh] at this
    rw [this]; norm_num
  · intro j
    funext r
    simp only [Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hs3, one_mul]
    rfl

/-- If: `(1/√3)·U·(a SIC)` has `∑ q_T² = 1/72`. -/
theorem moment_of_scaledSIC (Φ : Matrix (Fin 3) (Fin 9) ℂ) (hΦ : IsParseval Φ)
    (h : IsScaledSIC Φ) : moment2 Φ = 1 / 72 := by
  obtain ⟨v, hv, U, hU, hcol⟩ := h
  have hx := (isParseval_cols_iff Φ).1 hΦ
  set x := cols Φ with hxdef
  have hxc : ∀ j, x j = ((Real.sqrt 3 : ℂ)⁻¹) • (U *ᵥ v j) := hcol
  have hw : ∀ j, nsq (x j) = 1 / 3 := by
    intro j
    rw [hxc, nsq_smul, nsq_unitary hU, sic_nsq hv, map_inv₀, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hdel : ∀ m : Fin 9, D4 (fun j : Fin 8 => x (m.succAbove j)) = 1 / 18 := by
    intro m
    have hlt : nsq (x m) < 1 := by rw [hw]; norm_num
    obtain ⟨t, hT, hDt, -⟩ := whiten_exists _ _ (deletion_gram hx m) hlt
    set Φ' : Matrix (Fin 3) (Fin 8) ℂ :=
      Matrix.of fun r j => (rk1 t (x m) *ᵥ x (m.succAbove j)) r with hΦ'
    have hc' : cols Φ' = fun j => rk1 t (x m) *ᵥ x (m.succAbove j) := by
      funext j r; simp [cols, hΦ']
    have hP' : IsParseval Φ' := (isParseval_cols_iff _).2 (by rw [hc']; exact hT)
    have hW : IsWhitenedSICDeletion Φ' := by
      refine ⟨v, hv, Fin.succAboveEmb m, rk1 t (x m) * (((Real.sqrt 3 : ℂ)⁻¹) • U), ?_⟩
      intro j
      have : (fun r => Φ' r j) = cols Φ' j := rfl
      rw [this, hc']
      simp only [Fin.succAboveEmb_apply]
      rw [hxc (m.succAbove j), ← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    have h48 := moment2_of_whitened Φ' hP' hW
    have h6 := six_mul_moment2 Φ'
    rw [h48, hc'] at h6
    rw [← hDt, ← h6, hw]
    norm_num
  have hsum := D4_sum_deletions x
  simp only [hdel] at hsum
  have h6 := six_mul_moment2 Φ
  rw [← hxdef] at h6
  simp at hsum
  norm_num at hsum
  linarith

theorem momentNineEquality : MomentNineEquality := fun Φ hΦ =>
  ⟨fun h => scaledSIC_of_moment Φ hΦ h, fun h => moment_of_scaledSIC Φ hΦ h⟩

end SharpMoment39

