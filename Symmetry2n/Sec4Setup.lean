/-
Section 4 setup. A configuration with a symmetry `rotZ ω`, `Re ω ≥ √3/2`, `Im ω > 0`
(a rotation by an angle in `(0, π/6]` about `e₃`), collected in `Sec4Hyp`; the constant
`κ = (2 - √3)/4 = sin²(π/12)`; poles; the neighbour bound `m ≤ κ a_j² (1 - z_j²)`.
-/
module

public import Symmetry2n.RotZ

@[expose] public section

namespace Symmetry2n

open Matrix Finset

/-- `κ = (2 - √3)/4`. -/
noncomputable def kap : ℝ := (2 - √3) / 4

lemma sqrt3_gt : (1.7320 : ℝ) < √3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma sqrt3_lt : √3 < (1.7321 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma sqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma kap_pos : 0 < kap := by unfold kap; linarith [sqrt3_lt]
lemma kap_le_quarter : kap ≤ 1 / 4 := by unfold kap; linarith [sqrt3_gt]
lemma three_kap_le : 3 * kap ≤ 1 / 4 := by unfold kap; linarith [sqrt3_gt]
lemma kap_mul_le : kap * 14.92 ≤ 1 := by unfold kap; linarith [sqrt3_gt]

/-- The hypotheses of Section 4, in coordinates where the rotation axis is `e₃`. -/
structure Sec4Hyp (n : ℕ) (a : Fin n → ℝ) (u : Fin n → V3) (m : ℝ) (ω : ℂ)
    (τ : Fin n → Fin n) : Prop where
  hn : 3 ≤ n
  hm : 0 < m
  ha : ∀ i, 0 < a i
  hu : ∀ i, UnitV (u i)
  hinj : Function.Injective u
  hsum : ∑ i, a i = 2
  hcen : ∑ i, a i • u i = 0
  hrd : ∀ i j, i ≠ j → m ≤ rd a u i j
  hopt : IsBlochOptimal n m
  hω : Complex.normSq ω = 1
  hre : √3 / 2 ≤ ω.re
  him : 0 < ω.im
  hτ : ∀ i, u (τ i) = rotZ ω *ᵥ u i
  haτ : ∀ i, a (τ i) = a i

/-- A site is nonpolar when its third coordinate is not `±1`. -/
def Nonpolar (v : V3) : Prop := v 2 ^ 2 < 1

lemma dot_ge_neg_one {x y : V3} (hx : UnitV x) (hy : UnitV y) : -1 ≤ x ⬝ᵥ y := by
  rw [unitV_iff] at hx hy; rw [dot3]
  nlinarith [sq_nonneg (x 0 + y 0), sq_nonneg (x 1 + y 1), sq_nonneg (x 2 + y 2)]

lemma coord2_sq_le {v : V3} (hv : UnitV v) : v 2 ^ 2 ≤ 1 := by
  rw [unitV_iff] at hv; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- A unit vector with `v 2 = ε`, `ε² = 1`, is `(0, 0, ε)`. -/
lemma polar_coords {v : V3} (hv : UnitV v) {ε : ℝ} (hε : ε ^ 2 = 1) (h2 : v 2 = ε) :
    v 0 = 0 ∧ v 1 = 0 := by
  rw [unitV_iff] at hv
  rw [h2, hε] at hv
  constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

lemma polar_dot {v w : V3} (hv : UnitV v) {ε : ℝ} (hε : ε ^ 2 = 1) (h2 : v 2 = ε) :
    v ⬝ᵥ w = ε * w 2 := by
  obtain ⟨h0, h1⟩ := polar_coords hv hε h2
  rw [dot3, h0, h1, h2]; ring

lemma polar_eq {v w : V3} (hv : UnitV v) (hw : UnitV w) {ε : ℝ} (hε : ε ^ 2 = 1)
    (hv2 : v 2 = ε) (hw2 : w 2 = ε) : v = w := by
  obtain ⟨a0, a1⟩ := polar_coords hv hε hv2
  obtain ⟨b0, b1⟩ := polar_coords hw hε hw2
  ext k; fin_cases k <;> simp [a0, a1, b0, b1, hv2, hw2]

lemma not_nonpolar {v : V3} (hv : UnitV v) (h : ¬ Nonpolar v) : v 2 = 1 ∨ v 2 = -1 := by
  have h1 := coord2_sq_le hv
  have h2 : v 2 ^ 2 = 1 := le_antisymm h1 (not_lt.1 h)
  have : (v 2 - 1) * (v 2 + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

/-- A rotation `rotZ ζ` with `Im ζ ≠ 0` fixes only polar vectors. -/
lemma fix_rotZ_polar {ζ : ℂ} (hζ : ζ.im ≠ 0) {v : V3} (hv : UnitV v)
    (hfix : rotZ ζ *ᵥ v = v) : ¬ Nonpolar v := by
  rw [rotZ_mulVec] at hfix
  have e0 := congrFun hfix 0
  have e1 := congrFun hfix 1
  simp at e0 e1
  -- `Im ζ (x² + y²) = 0`
  have hk : ζ.im * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination (-(v 1)) * e0 + v 0 * e1
  have hxy : v 0 ^ 2 + v 1 ^ 2 = 0 := by
    rcases mul_eq_zero.1 hk with h | h
    · exact absurd h hζ
    · exact h
  rw [unitV_iff] at hv
  unfold Nonpolar; push_neg; nlinarith

lemma rotZ_mulVec_two (ζ : ℂ) (v : V3) : (rotZ ζ *ᵥ v) 2 = v 2 := by
  rw [rotZ_mulVec]; simp

lemma unitV_rotZ {ζ : ℂ} (hζ : Complex.normSq ζ = 1) {v : V3} (hv : UnitV v) :
    UnitV (rotZ ζ *ᵥ v) := by
  rw [unitV_iff] at hv ⊢
  rw [rotZ_mulVec]; simp
  rw [Complex.normSq_apply] at hζ
  nlinarith [hζ]

namespace Sec4Hyp

variable {n : ℕ} {a : Fin n → ℝ} {u : Fin n → V3} {m : ℝ} {ω : ℂ} {τ : Fin n → Fin n}

lemma im_sq_pos (H : Sec4Hyp n a u m ω τ) : 0 < (ω ^ 2).im := by
  have h1 : (0 : ℝ) < ω.re := by linarith [H.hre, sqrt3_gt]
  have : (ω ^ 2).im = 2 * ω.re * ω.im := by simp [sq, Complex.mul_im]; ring
  rw [this]; have := H.him; positivity

lemma im_cube_pos (H : Sec4Hyp n a u m ω τ) : 0 < (ω ^ 3).im := by
  have hre := H.hre
  have hn := H.hω
  rw [Complex.normSq_apply] at hn
  have hre2 : 3 / 4 ≤ ω.re ^ 2 := by
    have h0 : 0 ≤ √3 / 2 := by positivity
    have : (√3 / 2) ^ 2 ≤ ω.re ^ 2 := pow_le_pow_left₀ h0 hre 2
    rw [div_pow, sqrt3_sq] at this; linarith
  have : (ω ^ 3).im = ω.im * (3 * ω.re ^ 2 - ω.im ^ 2) := by
    simp [pow_succ, sq, Complex.mul_im, Complex.mul_re]; ring
  rw [this]
  apply mul_pos H.him
  nlinarith

/-- The neighbour bound: for a nonpolar site, `m ≤ κ a_j² (1 - z_j²)`. -/
lemma neighbor (H : Sec4Hyp n a u m ω τ) {j : Fin n} (hj : Nonpolar (u j)) :
    m ≤ kap * a j ^ 2 * (1 - u j 2 ^ 2) := by
  have hne : τ j ≠ j := by
    intro h
    have : rotZ ω *ᵥ u j = u j := by rw [← H.hτ, h]
    exact fix_rotZ_polar H.him.ne' (H.hu j) this hj
  have hr := H.hrd j (τ j) hne.symm
  unfold rd at hr
  rw [H.haτ, H.hτ, rotZ_mulVec, dot3] at hr
  simp at hr
  have hu := H.hu j
  rw [unitV_iff] at hu
  have hk : 1 - ω.re ≤ 2 * kap := by unfold kap; linarith [H.hre]
  have hxy : 0 ≤ u j 0 ^ 2 + u j 1 ^ 2 := by positivity
  have ha2 : 0 ≤ a j ^ 2 := sq_nonneg _
  have key : 1 - (u j 0 * (ω.re * u j 0 - ω.im * u j 1) + u j 1 * (ω.im * u j 0 + ω.re * u j 1)
      + u j 2 * u j 2) = (1 - ω.re) * (u j 0 ^ 2 + u j 1 ^ 2) := by
    nlinarith [hu]
  rw [key] at hr
  have h1 : 1 - u j 2 ^ 2 = u j 0 ^ 2 + u j 1 ^ 2 := by linarith
  rw [h1]
  calc m ≤ a j * a j * ((1 - ω.re) * (u j 0 ^ 2 + u j 1 ^ 2)) / 2 := hr
    _ ≤ a j * a j * ((2 * kap) * (u j 0 ^ 2 + u j 1 ^ 2)) / 2 := by
        have := mul_le_mul_of_nonneg_right hk hxy
        have h2 : 0 ≤ a j * a j := mul_self_nonneg _
        nlinarith
    _ = kap * a j ^ 2 * (u j 0 ^ 2 + u j 1 ^ 2) := by ring

/-- At most one site per pole. -/
lemma pole_unique (H : Sec4Hyp n a u m ω τ) {ε : ℝ} (hε : ε ^ 2 = 1) {i j : Fin n}
    (hi : u i 2 = ε) (hj : u j 2 = ε) : i = j :=
  H.hinj (polar_eq (H.hu i) (H.hu j) hε hi hj)

/-- A nonpolar site exists. -/
lemma exists_nonpolar (H : Sec4Hyp n a u m ω τ) : ∃ j, Nonpolar (u j) := by
  by_contra hcon
  push_neg at hcon
  have h3 := H.hn
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have p0 := not_nonpolar (H.hu i0) (hcon i0)
  have p1 := not_nonpolar (H.hu i1) (hcon i1)
  have p2 := not_nonpolar (H.hu i2) (hcon i2)
  have n01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have n02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have n12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have e1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have e2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rcases p0 with h0 | h0 <;> rcases p1 with h1 | h1 <;> rcases p2 with h2 | h2
  · exact n01 (H.pole_unique e1 h0 h1)
  · exact n01 (H.pole_unique e1 h0 h1)
  · exact n02 (H.pole_unique e1 h0 h2)
  · exact n12 (H.pole_unique e2 h1 h2)
  · exact n12 (H.pole_unique e1 h1 h2)
  · exact n02 (H.pole_unique e2 h0 h2)
  · exact n01 (H.pole_unique e2 h0 h1)
  · exact n01 (H.pole_unique e2 h0 h1)

/-- A nonpolar site of maximal weight among the nonpolar sites. -/
lemma exists_max_nonpolar (H : Sec4Hyp n a u m ω τ) :
    ∃ j0, Nonpolar (u j0) ∧ ∀ j, Nonpolar (u j) → a j ≤ a j0 := by
  classical
  obtain ⟨j, hj⟩ := H.exists_nonpolar
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => Nonpolar (u i))
    a ⟨j, by simp [hj]⟩
  refine ⟨j0, by simpa using hj0, fun i hi => hmax i (by simp [hi])⟩

lemma nonpolar_tau (H : Sec4Hyp n a u m ω τ) {j : Fin n} (hj : Nonpolar (u j)) :
    Nonpolar (u (τ j)) := by
  unfold Nonpolar at *; rw [H.hτ, rotZ_mulVec_two]; exact hj

lemma coord2_tau (H : Sec4Hyp n a u m ω τ) (j : Fin n) : u (τ j) 2 = u j 2 := by
  rw [H.hτ, rotZ_mulVec_two]

lemma u_tau2 (H : Sec4Hyp n a u m ω τ) (j : Fin n) :
    u (τ (τ j)) = rotZ (ω ^ 2) *ᵥ u j := by
  rw [H.hτ, H.hτ, mulVec_mulVec, rotZ_mul, sq]

lemma u_tau3 (H : Sec4Hyp n a u m ω τ) (j : Fin n) :
    u (τ (τ (τ j))) = rotZ (ω ^ 3) *ᵥ u j := by
  rw [H.hτ, u_tau2 H, mulVec_mulVec, rotZ_mul]
  congr 2; ring

/-- The four sites `j, τj, τ²j, τ³j` of a nonpolar orbit are distinct. -/
lemma four_distinct (H : Sec4Hyp n a u m ω τ) {j : Fin n} (hj : Nonpolar (u j)) :
    j ≠ τ j ∧ j ≠ τ (τ j) ∧ j ≠ τ (τ (τ j)) ∧ τ j ≠ τ (τ j) ∧ τ j ≠ τ (τ (τ j)) ∧
      τ (τ j) ≠ τ (τ (τ j)) := by
  have hj1 := H.nonpolar_tau hj
  have hj2 := H.nonpolar_tau hj1
  have k1 : ω.im ≠ 0 := H.him.ne'
  have k2 : (ω ^ 2).im ≠ 0 := H.im_sq_pos.ne'
  have k3 : (ω ^ 3).im ≠ 0 := H.im_cube_pos.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; apply fix_rotZ_polar k1 (H.hu j) _ hj
    rw [← H.hτ, ← h]
  · intro h; apply fix_rotZ_polar k2 (H.hu j) _ hj
    rw [← H.u_tau2, ← h]
  · intro h; apply fix_rotZ_polar k3 (H.hu j) _ hj
    rw [← H.u_tau3, ← h]
  · intro h; apply fix_rotZ_polar k1 (H.hu (τ j)) _ hj1
    rw [← H.hτ, ← h]
  · intro h; apply fix_rotZ_polar k2 (H.hu (τ j)) _ hj1
    rw [← H.u_tau2, ← h]
  · intro h; apply fix_rotZ_polar k1 (H.hu (τ (τ j))) _ hj2
    rw [← H.hτ, ← h]

end Sec4Hyp

end Symmetry2n
