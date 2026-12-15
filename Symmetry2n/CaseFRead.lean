/-
Section 4, Case F (both poles occupied): the inserted triples and the reading estimates.

At a pole `(0,0,ε)` of weight `pA` (`A` the largest nonpolar weight) we insert three sites of
weight `βA` at `(σ cos t, σ sin t, ε √(1-σ²))`, `t ∈ {0, 2π/3, 4π/3}`, with
`σ² = 4m / (3β²A²)`. The weight `β` is chosen from `p` as in the paper's table.
-/
module

public import Symmetry2n.Sec4Setup
public import Symmetry2n.Trig

@[expose] public section

namespace Symmetry2n

open Matrix Real

/-- Cosines of `0, 2π/3, 4π/3`. -/
noncomputable def cs3 : Fin 3 → ℝ := ![1, -1 / 2, -1 / 2]

/-- Sines of `0, 2π/3, 4π/3`. -/
noncomputable def sn3 : Fin 3 → ℝ := ![0, √3 / 2, -(√3 / 2)]

/-- The inserted site number `t` of the triple at the pole `(0,0,ε)` with radius `σ`. -/
noncomputable def tri (ε σ : ℝ) (t : Fin 3) : V3 := ![σ * cs3 t, σ * sn3 t, ε * √(1 - σ ^ 2)]

/-- The table: `β = 2/3` for `p ≤ 1/5`, `11/15` for `1/5 < p ≤ 1/4`, `3/4` for `p > 1/4`. -/
noncomputable def beta (p : ℝ) : ℝ := if p ≤ 1 / 5 then 2 / 3 else if p ≤ 1 / 4 then 11 / 15 else 3 / 4

/-- The radius of the triple. -/
noncomputable def sig (β m A : ℝ) : ℝ := √(4 / (3 * β ^ 2) * (m / A ^ 2))

lemma beta_ge (p : ℝ) : 2 / 3 ≤ beta p := by unfold beta; split_ifs <;> norm_num
lemma beta_le (p : ℝ) : beta p ≤ 3 / 4 := by unfold beta; split_ifs <;> norm_num

/-- Six replacements lose weight: `3β < 2 + p`. -/
lemma beta_weight {p : ℝ} (hp : 0 < p) : 3 * beta p < 2 + p := by
  unfold beta; split_ifs with h1 h2
  · linarith
  · push_neg at h1; linarith
  · push_neg at h1 h2; linarith

lemma cs_sn_sq (t : Fin 3) : cs3 t ^ 2 + sn3 t ^ 2 = 1 := by
  fin_cases t <;> simp [cs3, sn3] <;> nlinarith [sqrt3_sq]

lemma cs_sn_le (t t' : Fin 3) : cs3 t * cs3 t' + sn3 t * sn3 t' ≤ 1 := by
  nlinarith [cs_sn_sq t, cs_sn_sq t', sq_nonneg (cs3 t - cs3 t'), sq_nonneg (sn3 t - sn3 t')]

lemma cs_sn_ne {t t' : Fin 3} (h : t ≠ t') : cs3 t * cs3 t' + sn3 t * sn3 t' = -1 / 2 := by
  fin_cases t <;> fin_cases t' <;> simp_all [cs3, sn3] <;> nlinarith [sqrt3_sq]

lemma tri_unit {ε σ : ℝ} (hε : ε ^ 2 = 1) (hσ : σ ^ 2 ≤ 1) (t : Fin 3) : UnitV (tri ε σ t) := by
  rw [unitV_iff]
  simp only [tri, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h := cs_sn_sq t
  have hs : √(1 - σ ^ 2) ^ 2 = 1 - σ ^ 2 := Real.sq_sqrt (by linarith)
  calc (σ * cs3 t) ^ 2 + (σ * sn3 t) ^ 2 + (ε * √(1 - σ ^ 2)) ^ 2
      = σ ^ 2 * (cs3 t ^ 2 + sn3 t ^ 2) + ε ^ 2 * √(1 - σ ^ 2) ^ 2 := by ring
    _ = 1 := by rw [h, hε, hs]; ring

lemma tri_dot (ε σ : ℝ) (t : Fin 3) (v : V3) :
    tri ε σ t ⬝ᵥ v = σ * cs3 t * v 0 + σ * sn3 t * v 1 + √(1 - σ ^ 2) * (ε * v 2) := by
  rw [dot3]; simp [tri]; ring

/-- Two sites of the same triple: `1 - q·q' = 3σ²/2`. -/
lemma tri_dot_same {ε σ : ℝ} (hε : ε ^ 2 = 1) (hσ : σ ^ 2 ≤ 1) {t t' : Fin 3} (h : t ≠ t') :
    tri ε σ t ⬝ᵥ tri ε σ t' = 1 - 3 * σ ^ 2 / 2 := by
  rw [tri_dot]
  have hs : √(1 - σ ^ 2) ^ 2 = 1 - σ ^ 2 := Real.sq_sqrt (by linarith)
  have hc := cs_sn_ne h
  simp only [tri, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  calc σ * cs3 t * (σ * cs3 t') + σ * sn3 t * (σ * sn3 t') + √(1 - σ ^ 2) * (ε * (ε * √(1 - σ ^ 2)))
      = σ ^ 2 * (cs3 t * cs3 t' + sn3 t * sn3 t') + ε ^ 2 * √(1 - σ ^ 2) ^ 2 := by ring
    _ = 1 - 3 * σ ^ 2 / 2 := by rw [hc, hε, hs]; ring

/-- Sites of opposite triples: `q·q' ≤ -1/2` when `σ, σ' ≤ 1/2`. -/
lemma tri_dot_opp {ε σ σ' : ℝ} (hε : ε ^ 2 = 1) (hσ0 : 0 ≤ σ) (hσ'0 : 0 ≤ σ')
    (hσ : σ ^ 2 ≤ 1 / 4) (hσ' : σ' ^ 2 ≤ 1 / 4) (t t' : Fin 3) :
    tri ε σ t ⬝ᵥ tri (-ε) σ' t' ≤ -1 / 2 := by
  rw [tri_dot]
  simp only [tri, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hc := cs_sn_le t t'
  have hc' : -1 ≤ cs3 t * cs3 t' + sn3 t * sn3 t' := by
    nlinarith [cs_sn_sq t, cs_sn_sq t', sq_nonneg (cs3 t + cs3 t'), sq_nonneg (sn3 t + sn3 t')]
  have r1 : √3 / 2 ≤ √(1 - σ ^ 2) := by
    apply Real.le_sqrt_of_sq_le; rw [div_pow, sqrt3_sq]; linarith
  have r2 : √3 / 2 ≤ √(1 - σ' ^ 2) := by
    apply Real.le_sqrt_of_sq_le; rw [div_pow, sqrt3_sq]; linarith
  have hss : σ * σ' ≤ 1 / 4 := by nlinarith [sq_nonneg (σ - σ')]
  have hss0 : 0 ≤ σ * σ' := mul_nonneg hσ0 hσ'0
  have hprod : 3 / 4 ≤ √(1 - σ ^ 2) * √(1 - σ' ^ 2) := by
    have h0 : (0 : ℝ) ≤ √3 / 2 := by positivity
    have := mul_le_mul r1 r2 h0 (by positivity)
    have e : √3 / 2 * (√3 / 2) = 3 / 4 := by nlinarith [sqrt3_sq]
    linarith
  calc σ * cs3 t * (σ' * cs3 t') + σ * sn3 t * (σ' * sn3 t') +
        √(1 - σ ^ 2) * (ε * (-ε * √(1 - σ' ^ 2)))
      = σ * σ' * (cs3 t * cs3 t' + sn3 t * sn3 t') -
          ε ^ 2 * (√(1 - σ ^ 2) * √(1 - σ' ^ 2)) := by ring
    _ ≤ 1 / 4 - 3 / 4 := by
        rw [hε]
        have : σ * σ' * (cs3 t * cs3 t' + sn3 t * sn3 t') ≤ σ * σ' := by nlinarith
        linarith
    _ = -1 / 2 := by norm_num

/-- A new site against a retained unit vector `v`, given the angle condition. -/
lemma tri_retained {β A a m ε σ : ℝ} (t : Fin 3) {v : V3} (hv : UnitV v) (hε : ε ^ 2 = 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hβ : 0 < β) (hA : 0 < A) (ha : 0 < a) (hm : 0 ≤ m)
    (ht1 : √(m / (β * A * a)) ≤ 1)
    (hang : arcsin σ + 2 * arcsin √(m / (β * A * a)) ≤ arccos (ε * v 2)) :
    m ≤ β * A * a * (1 - tri ε σ t ⬝ᵥ v) / 2 := by
  have hv' : v 0 ^ 2 + v 1 ^ 2 + (ε * v 2) ^ 2 = 1 := by
    rw [unitV_iff] at hv; rw [mul_pow, hε]; linarith
  have hcb := chord_bound hσ0 hσ1 (cs_sn_sq t) hv' (Real.sqrt_nonneg _) ht1 hang
  rw [tri_dot]
  have hS : √(m / (β * A * a)) ^ 2 = m / (β * A * a) := Real.sq_sqrt (by positivity)
  rw [hS] at hcb
  have hpos : 0 < β * A * a := by positivity
  have : m = β * A * a * (m / (β * A * a)) := by field_simp
  rw [this]
  have e : σ * cs3 t * v 0 + σ * sn3 t * v 1 + √(1 - σ ^ 2) * (ε * v 2) =
      σ * cs3 t * v 0 + σ * sn3 t * v 1 + √(1 - σ ^ 2) * (ε * v 2) := rfl
  nlinarith [hcb, hpos]

/-- `√S ≤ k √S₀` from `S ≤ k² S₀`. -/
lemma sqrt_le_mul_sqrt {S S0 k : ℝ} (hk : 0 ≤ k) (h : S ≤ k ^ 2 * S0) : √S ≤ k * √S0 := by
  calc √S ≤ √(k ^ 2 * S0) := Real.sqrt_le_sqrt h
    _ = k * √S0 := by rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]

lemma mul_sqrt_le_sqrt {S S0 k : ℝ} (hk : 0 ≤ k) (h : k ^ 2 * S0 ≤ S) : k * √S0 ≤ √S := by
  calc k * √S0 = √(k ^ 2 * S0) := by rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]
    _ ≤ √S := Real.sqrt_le_sqrt h

/-- Generic form of the angle comparison. -/
lemma angle_generic {S0 S1 S2 S3 k1 k2 k3 c : ℝ} (hS0 : 0 < S0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    (hk3 : 0 < k3) (hc : 0 ≤ c) (h1 : S1 ≤ k1 ^ 2 * S0) (h2 : S2 ≤ k2 ^ 2 * S0)
    (h3 : k3 ^ 2 * S0 ≤ S3) (hS3 : S3 ≤ 1) (hkk : k1 + 2 * k2 ≤ c * k3) (hk13 : k1 ≤ k3)
    (hk23 : k2 ≤ k3) :
    arcsin √S1 + 2 * arcsin √S2 ≤ c * arcsin √S3 ∧ √S2 ≤ 1 := by
  have hX : 0 < √S0 := Real.sqrt_pos.2 hS0
  have e1 := sqrt_le_mul_sqrt hk1 h1
  have e2 := sqrt_le_mul_sqrt hk2 h2
  have e3 := mul_sqrt_le_sqrt hk3.le h3
  have hU1 : √S3 ≤ 1 := by rw [Real.sqrt_le_one]; exact hS3
  have hU0 : 0 < √S3 := lt_of_lt_of_le (mul_pos hk3 hX) e3
  have t1U : √S1 ≤ √S3 := by nlinarith
  have t2U : √S2 ≤ √S3 := by nlinarith
  refine ⟨arcsin_sum_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) t1U t2U hU1 hU0 ?_, by linarith⟩
  nlinarith

lemma m_div_le {m A a : ℝ} (hm : 0 ≤ m) (hA : 0 < A) (ha : 0 < a) (haA : a ≤ A) :
    m / A ^ 2 ≤ m / (A * a) := by
  apply div_le_div_of_nonneg_left hm (by positivity); nlinarith

/-- **Angle condition** for a retained site, at a pole of relative weight `p`:
`Z` is the cosine of the angle from the pole, `hpole` the old reading against the pole and
`hnb` the neighbour bound. -/
lemma angle_ok {p A a m Z : ℝ} (hp : 0 < p) (hA : 0 < A) (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m)
    (hZ1 : -1 ≤ Z) (hZ2 : Z ≤ 1) (hpole : m ≤ p * A * a * (1 - Z) / 2)
    (hnb : m ≤ kap * a ^ 2 * (1 - Z ^ 2)) :
    arcsin (sig (beta p) m A) + 2 * arcsin √(m / (beta p * A * a)) ≤ arccos Z ∧
      √(m / (beta p * A * a)) ≤ 1 := by
  unfold sig
  set S0 := m / (A * a) with hS0d
  have hS0 : 0 < S0 := by positivity
  have hH : m / A ^ 2 ≤ S0 := m_div_le hm.le hA ha haA
  have hH0 : 0 ≤ m / A ^ 2 := by positivity
  -- the pole reading in the form `S0 / p ≤ (1 - Z)/2`
  have hP : S0 / p ≤ (1 - Z) / 2 := by
    rw [hS0d, div_div, div_le_iff₀ (by positivity)]; nlinarith
  have hP1 : S0 / p ≤ 1 := by linarith
  have hhalf : 2 * arcsin √((1 - Z) / 2) = arccos Z := (arccos_eq_two_arcsin hZ1 hZ2).symm
  unfold beta
  split_ifs with h1 h2
  · -- row 1: `β = 2/3`, `p ≤ 1/5`
    have hS2 : m / (2 / 3 * A * a) = 3 / 2 * S0 := by rw [hS0d]; field_simp
    have k3 : (2.236 : ℝ) ^ 2 * S0 ≤ S0 / p := by
      rw [le_div_iff₀ hp]; nlinarith
    obtain ⟨hg, ht⟩ := angle_generic (S1 := 4 / (3 * (2 / 3) ^ 2) * (m / A ^ 2))
      (S2 := m / (2 / 3 * A * a)) (S3 := S0 / p) (k1 := 1.733) (k2 := 1.2248) (k3 := 2.236) (c := 2)
      hS0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; linarith) (by rw [hS2]; norm_num; linarith) k3 hP1 (by norm_num) (by norm_num)
      (by norm_num)
    refine ⟨?_, ht⟩
    have := arcsin_le_arcsin (Real.sqrt_le_sqrt hP)
    linarith
  · -- row 2: `β = 11/15`, `1/5 < p ≤ 1/4`
    have hS2 : m / (11 / 15 * A * a) = 15 / 11 * S0 := by rw [hS0d]; field_simp
    have k3 : (2 : ℝ) ^ 2 * S0 ≤ S0 / p := by
      rw [le_div_iff₀ hp]; nlinarith
    obtain ⟨hg, ht⟩ := angle_generic (S1 := 4 / (3 * (11 / 15) ^ 2) * (m / A ^ 2))
      (S2 := m / (11 / 15 * A * a)) (S3 := S0 / p) (k1 := 1.575) (k2 := 1.1678) (k3 := 2) (c := 2)
      hS0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; linarith) (by rw [hS2]; norm_num; linarith) k3 hP1 (by norm_num) (by norm_num)
      (by norm_num)
    refine ⟨?_, ht⟩
    have := arcsin_le_arcsin (Real.sqrt_le_sqrt hP)
    linarith
  · -- row 3: `β = 3/4`, `p > 1/4`; use the neighbour bound instead
    have hS2 : m / (3 / 4 * A * a) = 4 / 3 * S0 := by rw [hS0d]; field_simp
    have hk := kap_pos
    have hN : S0 / kap ≤ 1 - Z ^ 2 := by
      rw [hS0d, div_div, div_le_iff₀ (by positivity)]
      have : 0 ≤ 1 - Z ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right haA (mul_nonneg hk.le (mul_nonneg ha.le this))]
    have hN1 : S0 / kap ≤ 1 := by nlinarith [sq_nonneg Z]
    have k3 : (3.85 : ℝ) ^ 2 * S0 ≤ S0 / kap := by
      rw [le_div_iff₀ hk]; nlinarith [kap_mul_le]
    obtain ⟨hg, ht⟩ := angle_generic (S1 := 4 / (3 * (3 / 4) ^ 2) * (m / A ^ 2))
      (S2 := m / (3 / 4 * A * a)) (S3 := S0 / kap) (k1 := 1.5397) (k2 := 1.15471) (k3 := 3.85)
      (c := 1) hS0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; linarith) (by rw [hS2]; norm_num; linarith) k3 hN1 (by norm_num) (by norm_num)
      (by norm_num)
    refine ⟨?_, ht⟩
    have a1 := arcsin_le_arcsin (Real.sqrt_le_sqrt hN)
    have a2 := arcsin_sqrt_le_arccos hZ1 hZ2
    linarith

end Symmetry2n
