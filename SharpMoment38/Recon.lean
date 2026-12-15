module

public import SharpMoment38.Design
public import SharpMoment38.EqLow

/-!
# Rebuilding a SIC from an equality frame

* `sic_of_design`: nine unit vectors with frame operator `3 I` and second-moment operator
  `(3/4)(I + swap)` form a SIC (Cauchy–Schwarz on the overlaps).
* `recon_isSIC`: if eight unit vectors `uᵢ` (weights `3/8`) have frame tensor `F₀(2/9, k)` with
  `k₀ k₁ k₂ = 0`, then `vᵢ = D uᵢ` (`D² = diag((9 - 3 gₐ)/8)`, `gₐ = 1 - 2 kₐ²`) together with
  `v₈ = g` form a SIC.
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset ComplexConjugate

section Design

variable {v : Fin 9 → Fin 3 → ℂ}

lemma sum_ip_ip_of (hF : ∀ r s, ∑ a, v a r * conj (v a s) = if r = s then 3 else 0)
    (i j : Fin 9) : ∑ k, ip (v j) (v k) * ip (v k) (v i) = 3 * ip (v j) (v i) := by
  have : ∀ k, ip (v j) (v k) * ip (v k) (v i) =
      ∑ r, ∑ s, conj (v j r) * v i s * (v k r * conj (v k s)) := by
    intro k; rw [ip, ip, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  simp only [this]
  rw [← sum3_comm]
  have h2 : ∀ r s, ∑ k, conj (v j r) * v i s * (v k r * conj (v k s)) =
      conj (v j r) * v i s * (if r = s then 3 else 0) := by
    intro r s; rw [← Finset.mul_sum, hF]
  simp only [h2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [ip, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

lemma sum_ip2_ip2_of
    (hD : ∀ p q : Fin 3 × Fin 3, ∑ a, (v a p.1 * v a p.2) * conj (v a q.1 * v a q.2) = Msym p q)
    (i j : Fin 9) :
    ∑ k, ip (v j) (v k) ^ 2 * ip (v k) (v i) ^ 2 = 3 / 2 * ip (v j) (v i) ^ 2 := by
  have : ∀ k, ip (v j) (v k) ^ 2 * ip (v k) (v i) ^ 2 =
      ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3, conj (v j p.1 * v j p.2) * (v i q.1 * v i q.2) *
        ((v k p.1 * v k p.2) * conj (v k q.1 * v k q.2)) := by
    intro k
    rw [← sq_ip, ← sq_ip, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [map_mul]; ring
  simp only [this]
  rw [← sum3_comm]
  have h2 : ∀ p q : Fin 3 × Fin 3, ∑ k, conj (v j p.1 * v j p.2) * (v i q.1 * v i q.2) *
      ((v k p.1 * v k p.2) * conj (v k q.1 * v k q.2)) =
      conj (v j p.1 * v j p.2) * (v i q.1 * v i q.2) * Msym p q := by
    intro p q; rw [← Finset.mul_sum, hD]
  simp only [h2]
  simp only [Msym, Fintype.sum_prod_type, Fin.sum_univ_three, ip, map_mul]
  simp
  ring

/-- Nine unit vectors forming a tight frame and a 2-design are a SIC. -/
theorem sic_of_design (hn : ∀ i, ip (v i) (v i) = 1)
    (hF : ∀ r s, ∑ a, v a r * conj (v a s) = if r = s then 3 else 0)
    (hD : ∀ p q : Fin 3 × Fin 3, ∑ a, (v a p.1 * v a p.2) * conj (v a q.1 * v a q.2) = Msym p q) :
    IsSIC v := by
  refine ⟨fun i => by rw [dot_eq_ip, hn], ?_⟩
  intro i j hij
  rw [dot_eq_ip]
  set t : Fin 9 → ℝ := fun k => Complex.normSq (ip (v i) (v k)) with ht
  have h1 : ∑ k, t k = 3 := by
    have h := sum_ip_ip_of hF i i
    rw [hn, mul_one] at h
    simp only [ip_mul_ip_swap] at h
    exact_mod_cast h
  have h2 : ∑ k, t k ^ 2 = 3 / 2 := by
    have h := sum_ip2_ip2_of hD i i
    rw [hn, one_pow, mul_one] at h
    have e : ∀ k, ip (v i) (v k) ^ 2 * ip (v k) (v i) ^ 2 = ((t k ^ 2 : ℝ) : ℂ) := by
      intro k
      rw [← mul_pow, ip_mul_ip_swap]; push_cast; rfl
    simp only [e] at h
    apply Complex.ofReal_injective
    push_cast
    rw [← h]; push_cast; rfl
  have hti : t i = 1 := by simp [ht, hn]
  have hsum : ∑ k, (t k - 1 / 4) ^ 2 = 9 / 16 := by
    have e : ∀ k, (t k - 1 / 4) ^ 2 = t k ^ 2 - 1 / 2 * t k + 1 / 16 := fun k => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
    simp; norm_num
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hti] at hsum
  have hrest : ∑ k ∈ Finset.univ.erase i, (t k - 1 / 4) ^ 2 = 0 := by linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (t k - 1 / 4))).1 hrest j
    (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)
  have : t j = 1 / 4 := by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 hz]
  exact this

end Design

section Build

/-- The real direction `k = (k₀, k₁, -k₀ - k₁)`. -/
def Kr (k0 k1 : ℝ) : Fin 3 → ℝ := ![k0, k1, -k0 - k1]

/-- `gₐ = 1 - 2 kₐ²` (the ninth vector). -/
noncomputable def gK (k0 k1 : ℝ) (a : Fin 3) : ℝ := 1 - 2 * Kr k0 k1 a ^ 2

/-- `eₐ = (9 - 3 gₐ)/8 = (3/4)(1 + kₐ²)` (the square of the rescaling). -/
noncomputable def eK (k0 k1 : ℝ) (a : Fin 3) : ℝ := (9 - 3 * gK k0 k1 a) / 8

noncomputable def dK (k0 k1 : ℝ) (a : Fin 3) : ℝ := Real.sqrt (eK k0 k1 a)

/-- The candidate SIC: `vᵢ = D uᵢ` for `i < 8` and `v₈ = g`. -/
noncomputable def vrec (k0 k1 : ℝ) (u : Fin 8 → Fin 3 → ℂ) : Fin 9 → Fin 3 → ℂ :=
  @Fin.lastCases 8 (fun _ => Fin 3 → ℂ) (fun a => (gK k0 k1 a : ℂ))
    (fun i a => (dK k0 k1 a : ℂ) * u i a)

lemma vrec_last (k0 k1 : ℝ) (u : Fin 8 → Fin 3 → ℂ) :
    vrec k0 k1 u (Fin.last 8) = fun a => (gK k0 k1 a : ℂ) := by
  rw [vrec, Fin.lastCases_last]

lemma vrec_castSucc (k0 k1 : ℝ) (u : Fin 8 → Fin 3 → ℂ) (i : Fin 8) :
    vrec k0 k1 u (Fin.castSucc i) = fun a => (dK k0 k1 a : ℂ) * u i a := by
  simp [vrec]

lemma Kv_eq_Kr (k0 k1 : ℝ) (a : Fin 3) : Kv (k0 : ℂ) (k1 : ℂ) a = (Kr k0 k1 a : ℂ) := by
  fin_cases a <;> simp [Kv, Kr]

lemma F0t_eq (z k0 k1 : ℂ) (a b c d : Fin 3) :
    F0t z k0 k1 a b c d = if (a = c ∧ b = d) ∨ (a = d ∧ b = c) then
      1 / 3 + z * Kv k0 k1 a * Kv k0 k1 b else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [F0t, Kv] <;> ring

variable {k0 k1 : ℝ} (hg : k0 ^ 2 + k1 ^ 2 + (k0 + k1) ^ 2 = 1) (hk : k0 * k1 * (-k0 - k1) = 0)
include hg hk

lemma Kr_cube (a : Fin 3) : Kr k0 k1 a ^ 3 = Kr k0 k1 a / 2 := by
  fin_cases a <;> simp [Kr]
  · linear_combination (k0 / 2) * hg + hk
  · linear_combination (k1 / 2) * hg + hk
  · linear_combination ((-k0 - k1) / 2) * hg + hk

lemma gK_mem (a : Fin 3) : gK k0 k1 a = 0 ∨ gK k0 k1 a = 1 := by
  have h : gK k0 k1 a * (gK k0 k1 a - 1) = 0 := by
    unfold gK; linear_combination (4 * Kr k0 k1 a) * Kr_cube hg hk a
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

omit hk in
lemma gK_sum : gK k0 k1 0 + gK k0 k1 1 + gK k0 k1 2 = 1 := by
  simp [gK, Kr]; linear_combination (-2) * hg

lemma gK_K (a : Fin 3) : gK k0 k1 a * Kr k0 k1 a = 0 := by
  unfold gK; linear_combination (-2) * Kr_cube hg hk a

lemma gK_mul {a b : Fin 3} (hab : a ≠ b) : gK k0 k1 a * gK k0 k1 b = 0 := by
  have hs := gK_sum hg
  have h0 := gK_mem hg hk 0; have h1 := gK_mem hg hk 1; have h2 := gK_mem hg hk 2
  have key : ∀ x y z : ℝ, (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) → (z = 0 ∨ z = 1) →
      x + y + z = 1 → x * y = 0 ∧ x * z = 0 ∧ y * z = 0 := by
    intro x y z hx hy hz hxyz
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      (norm_num at hxyz <;> norm_num)
  obtain ⟨e01, e02, e12⟩ := key _ _ _ h0 h1 h2 hs
  fin_cases a <;> fin_cases b <;> simp at hab
  · exact e01
  · exact e02
  · rw [mul_comm]; exact e01
  · exact e12
  · rw [mul_comm]; exact e02
  · rw [mul_comm]; exact e12

lemma gK_sq (a : Fin 3) : gK k0 k1 a * gK k0 k1 a = gK k0 k1 a := by
  rcases gK_mem hg hk a with h | h <;> rw [h] <;> norm_num

omit hk in
lemma KK_off {a b : Fin 3} (hab : a ≠ b) :
    Kr k0 k1 a * Kr k0 k1 b = (gK k0 k1 a + gK k0 k1 b - 1) / 2 := by
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> simp [gK, Kr] <;>
    linear_combination (1 / 2) * hg

omit hg hk in
lemma Kr_sq (a : Fin 3) : Kr k0 k1 a * Kr k0 k1 a = (1 - gK k0 k1 a) / 2 := by
  unfold gK; ring

lemma eK_pos (a : Fin 3) : 0 < eK k0 k1 a := by
  unfold eK; rcases gK_mem hg hk a with h | h <;> rw [h] <;> norm_num

lemma dK_sq (a : Fin 3) : dK k0 k1 a * dK k0 k1 a = eK k0 k1 a :=
  Real.mul_self_sqrt (eK_pos hg hk a).le

lemma design_entry (a b c d : Fin 3) :
    (dK k0 k1 a : ℂ) * dK k0 k1 b * dK k0 k1 c * dK k0 k1 d *
      (8 / 3 * F0t ((2 / 9 : ℝ) : ℂ) (k0 : ℂ) (k1 : ℂ) a b c d) +
      (gK k0 k1 a : ℂ) * gK k0 k1 b * gK k0 k1 c * gK k0 k1 d = Msym (a, b) (c, d) := by
  have h29 : ((2 / 9 : ℝ) : ℂ) = 2 / 9 := by push_cast; ring
  rw [F0t_eq, Kv_eq_Kr, Kv_eq_Kr, h29]
  unfold Msym
  dsimp only
  -- the off-diagonal pair value
  have hpair : ∀ {a b : Fin 3}, a ≠ b →
      (dK k0 k1 a * dK k0 k1 a) * (dK k0 k1 b * dK k0 k1 b) *
        (8 / 3 * (1 / 3 + 2 / 9 * (Kr k0 k1 a * Kr k0 k1 b))) = 3 / 4 := by
    intro a b hab
    have hm := gK_mul hg hk hab
    rw [dK_sq hg hk, dK_sq hg hk, KK_off hg hab]
    unfold eK
    rcases gK_mem hg hk a with ha | ha <;> rcases gK_mem hg hk b with hb | hb <;>
      rw [ha, hb] at hm ⊢ <;> (norm_num at hm <;> norm_num)
  by_cases h1 : a = c ∧ b = d
  · obtain ⟨rfl, rfl⟩ := h1
    rw [if_pos (Or.inl ⟨rfl, rfl⟩), if_pos ⟨rfl, rfl⟩]
    by_cases hab : a = b
    · subst hab
      rw [if_pos ⟨rfl, rfl⟩]
      have key : (dK k0 k1 a * dK k0 k1 a) * (dK k0 k1 a * dK k0 k1 a) *
          (8 / 3 * (1 / 3 + 2 / 9 * (Kr k0 k1 a * Kr k0 k1 a))) +
          (gK k0 k1 a * gK k0 k1 a) * (gK k0 k1 a * gK k0 k1 a) = 3 / 2 := by
        rw [dK_sq hg hk, Kr_sq, gK_sq hg hk]
        unfold eK
        rcases gK_mem hg hk a with h | h <;> rw [h] <;> norm_num
      have key' := congrArg (fun x : ℝ => (x : ℂ)) key
      push_cast at key'
      linear_combination key'
    · rw [if_neg (fun h => hab h.1)]
      have key' := congrArg (fun x : ℝ => (x : ℂ)) (hpair hab)
      have hgg : (gK k0 k1 a : ℂ) * gK k0 k1 b = 0 := by exact_mod_cast gK_mul hg hk hab
      push_cast at key'
      linear_combination key' + ((gK k0 k1 a : ℂ) * gK k0 k1 b) * hgg
  · by_cases h2 : a = d ∧ b = c
    · obtain ⟨rfl, rfl⟩ := h2
      have hab : a ≠ b := fun h => h1 ⟨h, h.symm⟩
      rw [if_pos (Or.inr ⟨rfl, rfl⟩), if_neg h1, if_pos ⟨rfl, rfl⟩]
      have key' := congrArg (fun x : ℝ => (x : ℂ)) (hpair hab)
      have hgg : (gK k0 k1 a : ℂ) * gK k0 k1 b = 0 := by exact_mod_cast gK_mul hg hk hab
      push_cast at key'
      linear_combination key' + ((gK k0 k1 a : ℂ) * gK k0 k1 b) * hgg
    · rw [if_neg (by tauto), if_neg h1, if_neg h2]
      by_cases hac : a = c
      · subst hac
        have hbd : b ≠ d := fun h => h1 ⟨rfl, h⟩
        have hgg : (gK k0 k1 b : ℂ) * gK k0 k1 d = 0 := by exact_mod_cast gK_mul hg hk hbd
        linear_combination ((gK k0 k1 a : ℂ) * gK k0 k1 a) * hgg
      · have hgg : (gK k0 k1 a : ℂ) * gK k0 k1 c = 0 := by exact_mod_cast gK_mul hg hk hac
        linear_combination ((gK k0 k1 b : ℂ) * gK k0 k1 d) * hgg

/-- The reconstruction: an equality configuration gives a SIC. -/
theorem recon_isSIC (u : Fin 8 → Fin 3 → ℂ) (hT : WTight (fun _ : Fin 8 => (3 / 8 : ℝ)) u)
    (hu : ∀ i, nsq (u i) = 1)
    (hF : Ften (fun _ : Fin 8 => (3 / 8 : ℝ)) u = F0t ((2 / 9 : ℝ) : ℂ) (k0 : ℂ) (k1 : ℂ)) :
    IsSIC (vrec k0 k1 u) := by
  set p : Fin 8 → Fin 3 → ℝ := fun i a => Complex.normSq (u i a) with hp
  have hcol : ∀ a, ∑ i, 3 / 8 * p i a = 1 := by
    intro a
    have h := hT a a
    rw [if_pos rfl] at h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one, ← h]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hp, ← Complex.mul_conj]
    ring
  have hrow : ∀ i, ∑ a, p i a = 1 := fun i => by simpa [nsq, hp] using hu i
  have hG : ∀ a b, ∑ i, 3 / 8 * (p i a * p i b) = 1 / 3 + 2 / 9 * (Kr k0 k1 a * Kr k0 k1 b) := by
    intro a b
    have h := congrFun (congrFun (congrFun (congrFun hF a) b) a) b
    rw [F0t_eq, if_pos (Or.inl ⟨rfl, rfl⟩), Kv_eq_Kr, Kv_eq_Kr] at h
    have h1 : Ften (fun _ : Fin 8 => (3 / 8 : ℝ)) u a b a b =
        ((∑ i, 3 / 8 * (p i a * p i b) : ℝ) : ℂ) := by
      unfold Ften
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hp, ← Complex.mul_conj]
      ring
    apply Complex.ofReal_injective
    rw [← h1, h]
    push_cast
    ring
  set s : Fin 8 → ℝ := fun i => ∑ a, gK k0 k1 a * p i a with hsdef
  have hs1 : ∑ i, 3 / 8 * s i = 1 := by
    have e : ∑ i, 3 / 8 * s i = ∑ a, gK k0 k1 a * ∑ i, 3 / 8 * p i a := by
      simp only [hsdef, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    simp only [hcol, mul_one]
    rw [Fin.sum_univ_three]
    exact gK_sum hg
  have hs2 : ∑ i, 3 / 8 * s i ^ 2 = 1 / 3 := by
    have e : ∑ i, 3 / 8 * s i ^ 2 =
        ∑ a, ∑ b, gK k0 k1 a * gK k0 k1 b * ∑ i, 3 / 8 * (p i a * p i b) := by
      have e2 : ∀ i, s i ^ 2 = ∑ a, ∑ b, gK k0 k1 a * gK k0 k1 b * (p i a * p i b) := by
        intro i
        show (∑ a, gK k0 k1 a * p i a) ^ 2 = _
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      simp only [e2, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    simp only [hG, Fin.sum_univ_three]
    have hS := gK_sum hg
    have t0 := gK_K hg hk 0; have t1 := gK_K hg hk 1; have t2 := gK_K hg hk 2
    linear_combination (1 / 3 * (gK k0 k1 0 + gK k0 k1 1 + gK k0 k1 2 + 1)) * hS +
      (2 / 9 * (gK k0 k1 0 * Kr k0 k1 0 + gK k0 k1 1 * Kr k0 k1 1 + gK k0 k1 2 * Kr k0 k1 2)) *
        (t0 + t1 + t2)
  have hsi : ∀ i, s i = 1 / 3 := by
    have hz : ∑ i, 3 / 8 * (s i - 1 / 3) ^ 2 = 0 := by
      have e : ∀ i, 3 / 8 * (s i - 1 / 3) ^ 2 = 3 / 8 * s i ^ 2 - 2 / 3 * (3 / 8 * s i) + 1 / 24 :=
        fun i => by ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1, hs2]
      simp; norm_num
    intro i
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 hz i
      (Finset.mem_univ i)
    nlinarith [sq_nonneg (s i - 1 / 3)]
  have hnorm : ∀ i, ∑ a, eK k0 k1 a * p i a = 1 := by
    intro i
    have e : ∑ a, eK k0 k1 a * p i a = 9 / 8 * ∑ a, p i a - 3 / 8 * s i := by
      simp only [eK, hsdef, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e, hrow, hsi]; norm_num
  have hTu : ∀ r t, ∑ i, u i r * conj (u i t) = 8 / 3 * (if r = t then 1 else 0) := by
    intro r t
    have h := hT r t
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  have hDu : ∀ a b c d, ∑ i, (u i a * u i b) * conj (u i c * u i d) =
      8 / 3 * F0t ((2 / 9 : ℝ) : ℂ) (k0 : ℂ) (k1 : ℂ) a b c d := by
    intro a b c d
    rw [← hF]
    unfold Ften
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul]
    push_cast; ring
  apply sic_of_design
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [vrec_last]
      simp only [ip, Complex.conj_ofReal]
      have e : ∑ a, (gK k0 k1 a : ℂ) * gK k0 k1 a = ((∑ a, gK k0 k1 a * gK k0 k1 a : ℝ) : ℂ) := by
        push_cast; rfl
      rw [e]
      simp only [gK_sq hg hk]
      rw [Fin.sum_univ_three, gK_sum hg]
      simp
    · rw [vrec_castSucc]
      simp only [ip, map_mul, Complex.conj_ofReal]
      have e : ∑ a, (dK k0 k1 a : ℂ) * conj (u i a) * ((dK k0 k1 a : ℂ) * u i a) =
          ((∑ a, eK k0 k1 a * p i a : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← dK_sq hg hk a]
        simp only [hp, ← Complex.mul_conj]
        push_cast
        ring
      rw [e, hnorm]
      simp
  · intro r t
    rw [Fin.sum_univ_castSucc, vrec_last]
    simp only [vrec_castSucc, map_mul, Complex.conj_ofReal]
    have e : ∑ i : Fin 8, (dK k0 k1 r : ℂ) * u i r * ((dK k0 k1 t : ℂ) * conj (u i t)) =
        (dK k0 k1 r : ℂ) * dK k0 k1 t * ∑ i, u i r * conj (u i t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hTu]
    by_cases hrt : r = t
    · subst hrt
      simp only [if_true]
      have key : dK k0 k1 r * dK k0 k1 r * (8 / 3) + gK k0 k1 r * gK k0 k1 r = 3 := by
        rw [dK_sq hg hk, gK_sq hg hk]; unfold eK; ring
      have key' := congrArg (fun x : ℝ => (x : ℂ)) key
      push_cast at key'
      linear_combination key'
    · simp only [if_neg hrt, mul_zero]
      have hgg : (gK k0 k1 r : ℂ) * gK k0 k1 t = 0 := by exact_mod_cast gK_mul hg hk hrt
      linear_combination hgg
  · intro q q'
    rw [Fin.sum_univ_castSucc, vrec_last]
    simp only [vrec_castSucc]
    have e : ∑ i : Fin 8, ((dK k0 k1 q.1 : ℂ) * u i q.1 * ((dK k0 k1 q.2 : ℂ) * u i q.2)) *
        conj ((dK k0 k1 q'.1 : ℂ) * u i q'.1 * ((dK k0 k1 q'.2 : ℂ) * u i q'.2)) =
        (dK k0 k1 q.1 : ℂ) * dK k0 k1 q.2 * dK k0 k1 q'.1 * dK k0 k1 q'.2 *
          ∑ i, (u i q.1 * u i q.2) * conj (u i q'.1 * u i q'.2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_mul, Complex.conj_ofReal]
      ring
    rw [e, hDu, show Msym q q' = Msym (q.1, q.2) (q'.1, q'.2) from rfl,
      ← design_entry hg hk]
    simp only [map_mul, Complex.conj_ofReal]
    ring

end Build

end SharpMoment38
