module

public import SharpMoment38.Nine

/-!
# Every SIC in `ℂ³` is a tight frame and a 2-design

For nine unit vectors with pairwise squared overlaps `1/4`, the frame operator is `3 I` and
`∑ (vᵢ ⊗ vᵢ)(vᵢ ⊗ vᵢ)* = (3/4)(I + swap)`.  Both follow from the overlaps by a Frobenius-norm
computation: the squared distance to the target operator is zero.
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset ComplexConjugate

lemma sum4_comm {α β : Type*} [Fintype α] [Fintype β] (F : α → α → β → β → ℂ) :
    ∑ r, ∑ s, ∑ a, ∑ b, F r s a b = ∑ a, ∑ b, ∑ r, ∑ s, F r s a b := by
  have e1 : ∑ r, ∑ s, ∑ a, ∑ b, F r s a b = ∑ p : α × α, ∑ q : β × β, F p.1 p.2 q.1 q.2 := by
    simp only [Fintype.sum_prod_type]
  have e2 : ∑ a, ∑ b, ∑ r, ∑ s, F r s a b = ∑ q : β × β, ∑ p : α × α, F p.1 p.2 q.1 q.2 := by
    simp only [Fintype.sum_prod_type]
  rw [e1, e2, Finset.sum_comm]

lemma sum3_comm {α β : Type*} [Fintype α] [Fintype β] (F : α → α → β → ℂ) :
    ∑ r, ∑ s, ∑ a, F r s a = ∑ a, ∑ r, ∑ s, F r s a := by
  have e1 : ∑ r, ∑ s, ∑ a, F r s a = ∑ p : α × α, ∑ a, F p.1 p.2 a := by
    simp only [Fintype.sum_prod_type]
  have e2 : ∑ a, ∑ r, ∑ s, F r s a = ∑ a, ∑ p : α × α, F p.1 p.2 a := by
    simp only [Fintype.sum_prod_type]
  rw [e1, e2, Finset.sum_comm]

/-- Squared Frobenius distance between `∑ₐ wₐ wₐ*` and a Hermitian `M`. -/
lemma frob_expand {ι : Type*} [Fintype ι] (w : Fin 9 → ι → ℂ) (M : ι → ι → ℂ)
    (hM : ∀ r s, conj (M r s) = M s r) :
    (∑ r, ∑ s, (Complex.normSq ((∑ a, w a r * conj (w a s)) - M r s) : ℂ)) =
      (∑ a, ∑ b, (Complex.normSq (∑ r, conj (w a r) * w b r) : ℂ))
      - 2 * ∑ a, ∑ r, ∑ s, conj (w a r) * M r s * w a s
      + ∑ r, ∑ s, (Complex.normSq (M r s) : ℂ) := by
  have p1 : ∑ r, ∑ s, (∑ a, w a r * conj (w a s)) * conj (∑ a, w a r * conj (w a s)) =
      ∑ a, ∑ b, (Complex.normSq (∑ r, conj (w a r) * w b r) : ℂ) := by
    have : ∀ a b, (Complex.normSq (∑ r, conj (w a r) * w b r) : ℂ) =
        ∑ r, ∑ s, w a r * conj (w a s) * (conj (w b r) * w b s) := by
      intro a b
      rw [← Complex.mul_conj, mul_comm, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      simp only [map_mul, Complex.conj_conj]; ring
    simp only [this]
    rw [← sum4_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [map_mul, Complex.conj_conj]
  have p2 : ∑ r, ∑ s, (∑ a, w a r * conj (w a s)) * conj (M r s) =
      ∑ a, ∑ r, ∑ s, conj (w a r) * M r s * w a s := by
    simp only [hM, Finset.sum_mul]
    rw [sum3_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  have p3 : ∑ r, ∑ s, M r s * conj (∑ a, w a r * conj (w a s)) =
      ∑ a, ∑ r, ∑ s, conj (w a r) * M r s * w a s := by
    simp only [map_sum, map_mul, Complex.conj_conj, Finset.mul_sum]
    rw [sum3_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ => ?_
    ring
  have hL : ∀ r s, (Complex.normSq ((∑ a, w a r * conj (w a s)) - M r s) : ℂ) =
      (∑ a, w a r * conj (w a s)) * conj (∑ a, w a r * conj (w a s))
      - (∑ a, w a r * conj (w a s)) * conj (M r s) - M r s * conj (∑ a, w a r * conj (w a s))
      + (Complex.normSq (M r s) : ℂ) := by
    intro r s
    rw [← Complex.mul_conj, ← Complex.mul_conj, map_sub]; ring
  simp only [hL, Finset.sum_add_distrib, Finset.sum_sub_distrib, p1, p2, p3]
  ring

/-- If the squared Frobenius distance vanishes, `∑ₐ wₐ wₐ* = M` entrywise. -/
lemma frob_zero {ι : Type*} [Fintype ι] (w : Fin 9 → ι → ℂ) (M : ι → ι → ℂ)
    (hM : ∀ r s, conj (M r s) = M s r) (A B C : ℝ)
    (hA : ∑ a, ∑ b, Complex.normSq (∑ r, conj (w a r) * w b r) = A)
    (hB : ∑ a, ∑ r, ∑ s, conj (w a r) * M r s * w a s = (B : ℂ))
    (hC : ∑ r, ∑ s, Complex.normSq (M r s) = C) (h : A - 2 * B + C = 0) (r s : ι) :
    ∑ a, w a r * conj (w a s) = M r s := by
  have hsum : ∑ r, ∑ s, Complex.normSq ((∑ a, w a r * conj (w a s)) - M r s) = 0 := by
    have e := frob_expand w M hM
    rw [hB] at e
    have e' : ((∑ r, ∑ s, Complex.normSq ((∑ a, w a r * conj (w a s)) - M r s) : ℝ) : ℂ) =
        ((A - 2 * B + C : ℝ) : ℂ) := by
      push_cast
      rw [e, ← hA, ← hC]; push_cast; ring
    rw [h] at e'
    exact_mod_cast e'
  have hnn : ∀ r ∈ (Finset.univ : Finset ι),
      0 ≤ ∑ s, Complex.normSq ((∑ a, w a r * conj (w a s)) - M r s) :=
    fun r _ => Finset.sum_nonneg fun s _ => Complex.normSq_nonneg _
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum r (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun s _ => Complex.normSq_nonneg ((∑ a, w a r * conj (w a s)) - M r s))).1 h1 s
    (Finset.mem_univ _)
  exact sub_eq_zero.1 (Complex.normSq_eq_zero.1 h2)

/-! ### The SIC overlaps -/

section SIC

variable {v : Fin 9 → Fin 3 → ℂ}

lemma dot_eq_ip (a b : Fin 3 → ℂ) : star a ⬝ᵥ b = ip a b := by
  simp [dotProduct, ip]

lemma conj_ip (a b : Fin 3 → ℂ) : conj (ip a b) = ip b a := by
  simp [ip, map_sum, mul_comm]

lemma ip_mul_ip_swap (a b : Fin 3 → ℂ) : ip a b * ip b a = (Complex.normSq (ip a b) : ℂ) := by
  rw [← conj_ip a b, Complex.mul_conj]

lemma sic_self (hv : IsSIC v) (i : Fin 9) : ip (v i) (v i) = 1 := by
  rw [← dot_eq_ip]; exact hv.1 i

lemma sic_off (hv : IsSIC v) {i j : Fin 9} (h : i ≠ j) : Complex.normSq (ip (v i) (v j)) = 1 / 4 := by
  rw [← dot_eq_ip]; exact hv.2 i j h

lemma sic_normSq (hv : IsSIC v) (i j : Fin 9) :
    Complex.normSq (ip (v i) (v j)) = if i = j then 1 else 1 / 4 := by
  split_ifs with h
  · subst h; rw [sic_self hv]; simp
  · exact sic_off hv h

lemma sum_ite_nine (i : Fin 9) (x y : ℝ) :
    ∑ j : Fin 9, (if i = j then x else y) = x + 8 * y := by
  have : ∀ j : Fin 9, (if i = j then x else y) = y + (if i = j then x - y else 0) := by
    intro j; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- The frame identity `∑ vᵢ vᵢ* = 3 I`. -/
theorem sic_frame (hv : IsSIC v) (r s : Fin 3) :
    ∑ a, v a r * conj (v a s) = if r = s then 3 else 0 := by
  refine frob_zero v (fun r s => if r = s then (3 : ℂ) else 0) ?_ 27 27 27 ?_ ?_ ?_ (by norm_num) r s
  · intro r s; by_cases h : r = s
    · subst h; simp [map_ofNat]
    · simp [h, Ne.symm h]
  · have : ∀ a b : Fin 9, Complex.normSq (∑ r, conj (v a r) * v b r) =
        if a = b then 1 else 1 / 4 := fun a b => sic_normSq hv a b
    simp only [this, sum_ite_nine]; norm_num
  · have : ∀ a : Fin 9, ∑ r, ∑ s, conj (v a r) * (if r = s then (3 : ℂ) else 0) * v a s = 3 := by
      intro a
      have h1 := sic_self hv a
      simp only [ip] at h1
      simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      calc _ = 3 * ∑ r, conj (v a r) * v a r := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
        _ = 3 := by rw [h1]; ring
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    push_cast; ring
  · simp [Fin.sum_univ_three]; norm_num

/-- The target `(3/4)(I + swap)` of the second-moment operator. -/
noncomputable def Msym (p q : Fin 3 × Fin 3) : ℂ :=
  3 / 4 * ((if p.1 = q.1 ∧ p.2 = q.2 then 1 else 0) + (if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0))

lemma Msym_conj (p q : Fin 3 × Fin 3) : conj (Msym p q) = Msym q p := by
  unfold Msym
  have e1 : (p.1 = q.1 ∧ p.2 = q.2) ↔ (q.1 = p.1 ∧ q.2 = p.2) := ⟨fun h => ⟨h.1.symm, h.2.symm⟩,
    fun h => ⟨h.1.symm, h.2.symm⟩⟩
  have e2 : (p.1 = q.2 ∧ p.2 = q.1) ↔ (q.1 = p.2 ∧ q.2 = p.1) := ⟨fun h => ⟨h.2.symm, h.1.symm⟩,
    fun h => ⟨h.2.symm, h.1.symm⟩⟩
  simp only [map_mul, map_add]
  rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl]
  split_ifs <;> simp [map_ofNat]

lemma sq_ip (a b : Fin 3 → ℂ) :
    ∑ p : Fin 3 × Fin 3, conj (a p.1 * a p.2) * (b p.1 * b p.2) = ip a b ^ 2 := by
  rw [Fintype.sum_prod_type, sq, ip, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [map_mul]; ring

/-- The 2-design identity `∑ (vᵢ ⊗ vᵢ)(vᵢ ⊗ vᵢ)* = (3/4)(I + swap)`. -/
theorem sic_design (hv : IsSIC v) (p q : Fin 3 × Fin 3) :
    ∑ a, (v a p.1 * v a p.2) * conj (v a q.1 * v a q.2) = Msym p q := by
  refine frob_zero (fun a p => v a p.1 * v a p.2) Msym Msym_conj (27 / 2) (27 / 2) (27 / 2)
    ?_ ?_ ?_ (by norm_num) p q
  · have : ∀ a b : Fin 9, Complex.normSq
        (∑ p : Fin 3 × Fin 3, conj (v a p.1 * v a p.2) * (v b p.1 * v b p.2)) =
        if a = b then 1 else 1 / 16 := by
      intro a b
      rw [sq_ip, map_pow, sic_normSq hv]
      split_ifs <;> norm_num
    simp only [this, sum_ite_nine]; norm_num
  · have : ∀ a : Fin 9, ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
        conj (v a p.1 * v a p.2) * Msym p q * (v a q.1 * v a q.2) = 3 / 2 := by
      intro a
      have h1 := sic_self hv a
      simp only [ip, Fin.sum_univ_three] at h1
      simp only [Msym, Fintype.sum_prod_type, Fin.sum_univ_three, map_mul]
      simp
      linear_combination (3 / 2 * ((starRingEnd ℂ) (v a 0) * v a 0 +
        (starRingEnd ℂ) (v a 1) * v a 1 + (starRingEnd ℂ) (v a 2) * v a 2) + 3 / 2) * h1
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    push_cast; ring
  · simp [Msym, Fintype.sum_prod_type, Fin.sum_univ_three]; norm_num


/-! ### Triple products -/

/-- The triple product `⟨vᵢ,vⱼ⟩⟨vⱼ,vₖ⟩⟨vₖ,vᵢ⟩`. -/
noncomputable def tp (v : Fin 9 → Fin 3 → ℂ) (i j k : Fin 9) : ℂ :=
  ip (v i) (v j) * ip (v j) (v k) * ip (v k) (v i)

lemma tp_cyc (i j k : Fin 9) : tp v j k i = tp v i j k := by unfold tp; ring

lemma sum_ip_ip (hv : IsSIC v) (i j : Fin 9) :
    ∑ k, ip (v j) (v k) * ip (v k) (v i) = 3 * ip (v j) (v i) := by
  have : ∀ k, ip (v j) (v k) * ip (v k) (v i) =
      ∑ r, ∑ s, conj (v j r) * v i s * (v k r * conj (v k s)) := by
    intro k; rw [ip, ip, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  simp only [this]
  rw [← sum3_comm]
  have h2 : ∀ r s, ∑ k, conj (v j r) * v i s * (v k r * conj (v k s)) =
      conj (v j r) * v i s * (if r = s then 3 else 0) := by
    intro r s; rw [← Finset.mul_sum, sic_frame hv]
  simp only [h2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [ip, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

lemma sum_tp (hv : IsSIC v) {i j : Fin 9} (h : i ≠ j) : ∑ k, tp v i j k = 3 / 4 := by
  have e : ∀ k, tp v i j k = ip (v i) (v j) * (ip (v j) (v k) * ip (v k) (v i)) := by
    intro k; unfold tp; ring
  simp only [e, ← Finset.mul_sum, sum_ip_ip hv]
  rw [show ip (v i) (v j) * (3 * ip (v j) (v i)) = 3 * (ip (v i) (v j) * ip (v j) (v i)) by ring,
    ip_mul_ip_swap, sic_off hv h]
  push_cast; ring

lemma sum_ip2_ip2 (hv : IsSIC v) (i j : Fin 9) :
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
    intro p q; rw [← Finset.mul_sum, sic_design hv]
  simp only [h2]
  simp only [Msym, Fintype.sum_prod_type, Fin.sum_univ_three, ip, map_mul]
  simp
  ring

lemma sum_tp_sq (hv : IsSIC v) {i j : Fin 9} (h : i ≠ j) : ∑ k, tp v i j k ^ 2 = 3 / 32 := by
  have e : ∀ k, tp v i j k ^ 2 = ip (v i) (v j) ^ 2 * (ip (v j) (v k) ^ 2 * ip (v k) (v i) ^ 2) := by
    intro k; unfold tp; ring
  simp only [e, ← Finset.mul_sum, sum_ip2_ip2 hv]
  rw [show ip (v i) (v j) ^ 2 * (3 / 2 * ip (v j) (v i) ^ 2) =
      3 / 2 * (ip (v i) (v j) * ip (v j) (v i)) ^ 2 by ring, ip_mul_ip_swap, sic_off hv h]
  push_cast; ring

lemma tp_rep1 (hv : IsSIC v) {i j : Fin 9} (h : i ≠ j) : tp v i j i = 1 / 4 := by
  unfold tp
  rw [sic_self hv, mul_one, ip_mul_ip_swap, sic_off hv h]; push_cast; ring

lemma tp_rep2 (hv : IsSIC v) {i j : Fin 9} (h : i ≠ j) : tp v i j j = 1 / 4 := by
  unfold tp
  rw [sic_self hv, mul_one, ip_mul_ip_swap, sic_off hv h]; push_cast; ring

/-- `3/32 + Re t + 2 Re t²`, the value of `dd²` on three distinct SIC vectors. -/
noncomputable def Fv (v : Fin 9 → Fin 3 → ℂ) (i j k : Fin 9) : ℝ :=
  3 / 32 + (tp v i j k).re + 2 * (tp v i j k ^ 2).re

lemma Fv_cyc (i j k : Fin 9) : Fv v j k i = Fv v i j k := by simp only [Fv, tp_cyc]

lemma sum_Fv (hv : IsSIC v) {i j : Fin 9} (h : i ≠ j) : ∑ k, Fv v i j k = 57 / 32 := by
  simp only [Fv, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, sum_tp hv h,
    sum_tp_sq hv h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

lemma Fv_rep1 (hv : IsSIC v) {i j : Fin 9} (h : i ≠ j) : Fv v i j i = 15 / 32 := by
  simp only [Fv, tp_rep1 hv h]; norm_num

lemma Fv_rep2 (hv : IsSIC v) {i j : Fin 9} (h : i ≠ j) : Fv v i j j = 15 / 32 := by
  simp only [Fv, tp_rep2 hv h]; norm_num

/-- The Gram determinant formula for `|det(a, b, c)|²`. -/
lemma dd_gram (a b c : Fin 3 → ℂ) :
    (dd a b c : ℂ) = ip a a * ip b b * ip c c + ip a b * ip b c * ip c a
      + ip a c * ip c b * ip b a - ip a a * ip b c * ip c b - ip b b * ip a c * ip c a
      - ip c c * ip a b * ip b a := by
  rw [dd, ← Complex.mul_conj]
  simp only [detv, ip, Fin.sum_univ_three, map_sub, map_add, map_mul]
  ring

lemma dd_sic (hv : IsSIC v) {i j k : Fin 9} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    dd (v i) (v j) (v k) ^ 2 = Fv v i j k := by
  set t := tp v i j k with ht
  have hc : conj t = ip (v i) (v k) * ip (v k) (v j) * ip (v j) (v i) := by
    rw [ht, tp]; simp only [map_mul, conj_ip]; ring
  have hg := dd_gram (v i) (v j) (v k)
  rw [sic_self hv, sic_self hv, sic_self hv] at hg
  have h1 : ip (v j) (v k) * ip (v k) (v j) = 1 / 4 := by
    rw [ip_mul_ip_swap, sic_off hv hjk]; push_cast; ring
  have h2 : ip (v i) (v k) * ip (v k) (v i) = 1 / 4 := by
    rw [ip_mul_ip_swap, sic_off hv hik]; push_cast; ring
  have h3 : ip (v i) (v j) * ip (v j) (v i) = 1 / 4 := by
    rw [ip_mul_ip_swap, sic_off hv hij]; push_cast; ring
  have hd : (dd (v i) (v j) (v k) : ℂ) = 1 / 4 + t + conj t := by
    rw [hg, hc, ht, tp]; linear_combination (-1 : ℂ) * h1 - h2 - h3
  have hdr : dd (v i) (v j) (v k) = 1 / 4 + 2 * t.re := by
    have := congrArg Complex.re hd
    simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re] at this
    rw [this]; norm_num; ring
  have hn : Complex.normSq t = 1 / 64 := by
    rw [ht, tp, map_mul, map_mul, sic_off hv hij, sic_off hv hjk, ← conj_ip, Complex.normSq_conj,
      sic_off hv hik]; norm_num
  rw [Complex.normSq_apply] at hn
  have hsq : (t ^ 2).re = t.re * t.re - t.im * t.im := by rw [sq, Complex.mul_re]
  rw [hdr, Fv, ← ht, hsq]
  nlinarith [hn]


/-! ### Deleting one SIC vector -/

lemma inner_erase (hv : IsSIC v) {m a b : Fin 9} (ha : a ≠ m) (hb : b ≠ m) (hab : a ≠ b) :
    ∑ c ∈ Finset.univ.erase m, dd (v a) (v b) (v c) ^ 2 = 27 / 32 - Fv v a b m := by
  have hpt : ∀ c, dd (v a) (v b) (v c) ^ 2 =
      Fv v a b c - (if c = a then 15 / 32 else 0) - (if c = b then 15 / 32 else 0) := by
    intro c
    by_cases hca : c = a
    · subst hca; rw [dd_self13, Fv_rep1 hv hab]; simp [hab]
    by_cases hcb : c = b
    · subst hcb; rw [dd_self23, Fv_rep2 hv hab]; simp [Ne.symm hab]
    rw [dd_sic hv hab (Ne.symm hcb) (Ne.symm hca)]; simp [hca, hcb]
  simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_erase, ne_eq, ha, hb,
    not_false_eq_true, Finset.mem_univ, and_self, if_true]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ m), sum_Fv hv hab]
  ring

lemma middle_erase (hv : IsSIC v) {m a : Fin 9} (ha : a ≠ m) :
    ∑ b ∈ Finset.univ.erase m, ∑ c ∈ Finset.univ.erase m, dd (v a) (v b) (v c) ^ 2 = 81 / 16 := by
  have hpt : ∀ b ∈ Finset.univ.erase m, ∑ c ∈ Finset.univ.erase m, dd (v a) (v b) (v c) ^ 2 =
      (27 / 32 - Fv v m a b) - (if b = a then 27 / 32 - Fv v m a b else 0) := by
    intro b hb
    have hbm : b ≠ m := (Finset.mem_erase.1 hb).1
    by_cases hba : b = a
    · subst hba; simp [dd_self12]
    · rw [inner_erase hv ha hbm (Ne.symm hba), Fv_cyc]; simp [hba]
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_erase, ne_eq, ha,
    not_false_eq_true, Finset.mem_univ, and_self, if_true, Finset.sum_const, Finset.card_erase_of_mem,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ m), sum_Fv hv (Ne.symm ha), Fv_rep1 hv (Ne.symm ha),
    Fv_rep2 hv (Ne.symm ha)]
  norm_num

theorem sum_erase_dd (hv : IsSIC v) (m : Fin 9) :
    ∑ a ∈ Finset.univ.erase m, ∑ b ∈ Finset.univ.erase m, ∑ c ∈ Finset.univ.erase m,
      dd (v a) (v b) (v c) ^ 2 = 81 / 2 := by
  rw [Finset.sum_congr rfl fun a ha => middle_erase hv (Finset.mem_erase.1 ha).1]
  simp [Finset.card_erase_of_mem]
  norm_num

lemma map_eq_erase (e : Fin 8 ↪ Fin 9) : ∃ m, Finset.univ.map e = Finset.univ.erase m := by
  have hc : (Finset.univ.map e).card = 8 := by simp
  obtain ⟨m, hm⟩ : ∃ m, m ∉ Finset.univ.map e := by
    by_contra h
    simp only [not_exists, not_not] at h
    have := Finset.card_le_card (fun x (_ : x ∈ (Finset.univ : Finset (Fin 9))) => h x)
    simp [hc] at this
  refine ⟨m, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    exact Finset.mem_erase.2 ⟨fun h => hm (h ▸ hx), Finset.mem_univ _⟩
  · rw [hc, Finset.card_erase_of_mem (Finset.mem_univ m)]; simp

lemma det_frame_minus (hv : IsSIC v) (m : Fin 9) :
    (Matrix.of fun r s => (if r = s then (3 : ℂ) else 0) - v m r * conj (v m s)).det = 18 := by
  have h1 := sic_self hv m
  simp only [ip, Fin.sum_univ_three] at h1
  rw [Matrix.det_fin_three]
  simp
  linear_combination (-9 : ℂ) * h1

/-- **Equality case, "if" direction.** A Parseval frame that is a whitened deletion of a SIC
has second moment exactly `1/48`. -/
theorem moment2_of_whitened (Φ : Matrix (Fin 3) (Fin 8) ℂ) (hΦ : IsParseval Φ)
    (h : IsWhitenedSICDeletion Φ) : moment2 Φ = 1 / 48 := by
  obtain ⟨v, hv, e, A, hcol⟩ := h
  obtain ⟨m, hm⟩ := map_eq_erase e
  have hcols : cols Φ = fun j => A *ᵥ v (e j) := funext fun j => hcol j
  have hD : D4 (fun j => v (e j)) = 81 / 2 := by
    rw [← sum_erase_dd hv m, ← hm]
    simp [Finset.sum_map, D4]
  -- the whitening determinant
  set V8 : Matrix (Fin 3) (Fin 8) ℂ := Matrix.of fun r j => v (e j) r with hV8
  have hΦV : Φ = A * V8 := by
    ext r j
    have := congrFun (hcol j) r
    simp only [Matrix.mulVec, dotProduct] at this
    simp [Matrix.mul_apply, hV8, this]
  have hG : V8 * V8ᴴ = Matrix.of fun r s => (if r = s then (3 : ℂ) else 0) - v m r * conj (v m s) := by
    ext r s
    simp only [Matrix.mul_apply, hV8, Matrix.conjTranspose_apply, Matrix.of_apply]
    have e1 : ∑ j, v (e j) r * star (v (e j) s) =
        ∑ x ∈ Finset.univ.map e, v x r * conj (v x s) := by
      rw [Finset.sum_map]; rfl
    rw [e1, hm, Finset.sum_erase_eq_sub (Finset.mem_univ m), sic_frame hv]
  have hdet : A.det * 18 * star A.det = 1 := by
    have := congrArg Matrix.det hΦ
    rw [IsParseval] at hΦ
    rw [hΦV, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A, hG,
      Matrix.det_mul, Matrix.det_mul, det_frame_minus hv m, Matrix.det_conjTranspose,
      Matrix.det_one] at this
    exact this
  have hnA : Complex.normSq A.det = 1 / 18 := by
    have h2 : (Complex.normSq A.det : ℂ) * 18 = 1 := by
      rw [← Complex.mul_conj]; rw [← hdet]; simp only [Complex.star_def]; ring
    have h3 : Complex.normSq A.det * 18 = 1 := by exact_mod_cast h2
    linarith
  have h6 := six_mul_moment2 Φ
  rw [hcols, D4_mulVec, hnA, hD] at h6
  linarith

end SIC

end SharpMoment38
