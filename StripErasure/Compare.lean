import StripErasure.Ceiling
import StripErasure.Slab
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
The comparison of frames with slabs, `k = d + 1`.
-/
namespace StripErasureProof
open Matrix StripErasure

variable {k d n s : ℕ}

/-! ### From a frame to points -/

theorem width_bound (hd : 1 ≤ d) (hn : 2 * (d + 1) ^ 2 ≤ n) (F : Matrix (Fin (d + 1)) (Fin n) ℝ)
    (hF : F ∈ parseval (d + 1) n) :
    sigma (d + 1) F ≤ 2 * ((d : ℝ) + 1) ^ 2 * w d ⌈(n : ℝ) / (2 * ((d : ℝ) + 1))⌉₊ ^ 2 / n := by
  have hn1 : 1 ≤ n := by nlinarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hd' : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  obtain ⟨i₀, J, hJ, hlight⟩ := light_chart (by omega) hn1 hF
  push_cast at hJ hlight
  set m := ⌈(n : ℝ) / (2 * ((d : ℝ) + 1))⌉₊ with hm
  have hmJ : m ≤ J.card := Nat.ceil_le.2 (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hdm : d + 1 ≤ m := by
    have h1 : ((d + 1 : ℕ) : ℝ) ≤ (n : ℝ) / (2 * ((d : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      have : (2 * ((d : ℝ) + 1) ^ 2) ≤ n := by exact_mod_cast hn
      push_cast; nlinarith
    exact (Nat.cast_le (α := ℝ)).1 (h1.trans (Nat.le_ceil _))
  obtain ⟨J', hJ', hJm⟩ := Finset.exists_subset_card_eq hmJ
  let e : Fin m ↪ Fin n := (J'.orderEmbOfFin hJm).toEmbedding
  have he : ∀ t, e t ∈ J := fun t => hJ' (J'.orderEmbOfFin_mem hJm t)
  let p : Fin m → Fin d → ℝ := fun t i => F (i₀.succAbove i) (e t) / F i₀ (e t)
  let q : Fin m → Fin d → ℝ := fun t i => (p t i + 1) / 2
  have hq : q ∈ cube d m := fun t i => by
    have h1 := abs_le.1 (abs_div_le_one ((hlight _ (he t)).2 (i₀.succAbove i)))
    have h2 : -1 ≤ p t i := h1.1
    have h3 : p t i ≤ 1 := h1.2
    exact ⟨by simp only [q]; linarith, by simp only [q]; linarith⟩
  obtain ⟨T, hT, hTq⟩ := point_attained hdm q
  obtain ⟨a, b, ha, hab⟩ := slab_attained hd q T
  rw [hTq] at hab
  have hW := le_w hd hq
  set W := pointWidth q with hWdef
  have hW0 : 0 ≤ W := point_nonneg q
  let c : ℝ := ∑ i, a i + 2 * b
  let y : Fin (d + 1) → ℝ := i₀.insertNth c a
  have hy : 1 ≤ y ⬝ᵥ y := by
    have : y ⬝ᵥ y = c * c + a ⬝ᵥ a := by
      simp only [dotProduct]; rw [Fin.sum_univ_succAbove _ i₀]; simp [y]
    rw [this, ha]; nlinarith [mul_self_nonneg c]
  have hterm : ∀ t ∈ T, (y ⬝ᵥ column F (e t)) ^ 2 ≤ 2 * ((d : ℝ) + 1) / n * W ^ 2 := by
    intro t ht
    have h1 : y ⬝ᵥ column F (e t) = F i₀ (e t) * (2 * (a ⬝ᵥ q t + b)) := by
      have h2 : y ⬝ᵥ column F (e t) = c * F i₀ (e t) + ∑ i, a i * F (i₀.succAbove i) (e t) := by
        simp only [dotProduct]; rw [Fin.sum_univ_succAbove _ i₀]; simp [y, column]
      have h3 : ∀ i, a i * F (i₀.succAbove i) (e t) = F i₀ (e t) * (2 * (a i * q t i) - a i) := fun i => by
        conv_lhs => rw [entry_eq_mul ((hlight _ (he t)).2 (i₀.succAbove i))]
        simp only [q, p]; ring
      rw [h2, Finset.sum_congr rfl fun i _ => h3 i, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [c, dotProduct]; ring
    rw [h1, mul_pow]
    refine mul_le_mul ((sq_le_dot_self (column F (e t)) i₀).trans (hlight _ (he t)).1) ?_ (sq_nonneg _) (by positivity)
    obtain ⟨h4, h5⟩ := abs_le.1 (hab t ht)
    exact sq_le_sq' (by linarith) (by linarith)
  refine (sigma_le F (T := T.map e) (by rw [Finset.card_map, hT])).trans (least_le_of F _ hy ?_)
  rw [quad, Finset.sum_map]
  calc ∑ t ∈ T, (y ⬝ᵥ column F (e t)) ^ 2 ≤ T.card • (2 * ((d : ℝ) + 1) / n * W ^ 2) :=
        Finset.sum_le_card_nsmul _ _ _ hterm
    _ = 2 * ((d : ℝ) + 1) ^ 2 * W ^ 2 / n := by rw [hT, nsmul_eq_mul]; push_cast; ring
    _ ≤ 2 * ((d : ℝ) + 1) ^ 2 * w d m ^ 2 / n := by gcongr

/-! ### Whitening -/

/-- The bilinear form with Gram matrix `V * Vᵀ`. -/
noncomputable def gramForm (V : Matrix (Fin k) (Fin n) ℝ) : LinearMap.BilinForm ℝ (Fin k → ℝ) :=
  LinearMap.mk₂ ℝ (fun u v => (u ᵥ* V) ⬝ᵥ (v ᵥ* V))
    (fun u u' v => by rw [add_vecMul, add_dotProduct])
    (fun c u v => by rw [smul_vecMul, smul_dotProduct])
    (fun u v v' => by rw [add_vecMul, dotProduct_add])
    (fun c u v => by rw [smul_vecMul, dotProduct_smul])

theorem exists_whitening (V : Matrix (Fin k) (Fin n) ℝ) (hV : ∀ z : Fin k → ℝ, z ≠ 0 → 0 < quad V Finset.univ z) :
    ∃ A : Matrix (Fin k) (Fin k) ℝ, A * V ∈ parseval k n := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hsymm : (gramForm V).IsSymm := ⟨fun u v => dotProduct_comm (u ᵥ* V) (v ᵥ* V)⟩
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  have hdim : Module.finrank ℝ (Fin k → ℝ) = k := Module.finrank_fin_fun ℝ
  let u : Fin k → Fin k → ℝ := fun i => v (Fin.cast hdim.symm i)
  have hu : ∀ i j, i ≠ j → (u i ᵥ* V) ⬝ᵥ (u j ᵥ* V) = 0 := fun i j hij =>
    hv (fun h => hij (Fin.cast_injective _ h))
  have hpos : ∀ i, 0 < (u i ᵥ* V) ⬝ᵥ (u i ᵥ* V) := fun i => by
    rw [← quad_univ]; exact hV _ (v.ne_zero _)
  refine ⟨Matrix.of fun i => (√((u i ᵥ* V) ⬝ᵥ (u i ᵥ* V)))⁻¹ • u i, ?_⟩
  change _ * _ = _
  ext i j
  have h1 : ∀ i, (fun l => ((Matrix.of fun i => (√((u i ᵥ* V) ⬝ᵥ (u i ᵥ* V)))⁻¹ • u i) * V) i l) =
      (√((u i ᵥ* V) ⬝ᵥ (u i ᵥ* V)))⁻¹ • (u i ᵥ* V) := fun i => by
    rw [← smul_vecMul]; rfl
  have h2 : ∀ (M : Matrix (Fin k) (Fin n) ℝ), (M * Mᵀ) i j = (fun l => M i l) ⬝ᵥ (fun l => M j l) := fun M => rfl
  rw [h2, h1, h1, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rcases eq_or_ne i j with rfl | hij
  · rw [one_apply_eq, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hpos i).le, inv_mul_cancel₀ (hpos i).ne']
  · rw [one_apply_ne hij, hu i j hij, mul_zero, mul_zero]

/-! ### From points to a frame -/

/-- The points `q j`, moved by the center of the cube, with a first entry `1`. -/
noncomputable def lift (q : Fin n → Fin d → ℝ) : Matrix (Fin (d + 1)) (Fin n) ℝ :=
  Matrix.of fun i j => (Fin.cons 1 (fun l => q j l - 1 / 2) : Fin (d + 1) → ℝ) i

theorem dot_lift (q : Fin n → Fin d → ℝ) (y : Fin (d + 1) → ℝ) (j : Fin n) :
    y ⬝ᵥ column (lift q) j = y 0 + ∑ i, y i.succ * (q j i - 1 / 2) := by
  simp [dotProduct, Fin.sum_univ_succ, column, lift]

theorem center_sq_le {q : Fin n → Fin d → ℝ} (hq : q ∈ cube d n) (j : Fin n) :
    ∑ i, (q j i - 1 / 2) ^ 2 ≤ (d : ℝ) / 4 := by
  calc ∑ i, (q j i - 1 / 2) ^ 2 ≤ ∑ _i : Fin d, (1 / 4 : ℝ) :=
        Finset.sum_le_sum fun i _ => by nlinarith [hq j i]
    _ = (d : ℝ) / 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem lift_quad_ge (hd : 1 ≤ d) {q : Fin n → Fin d → ℝ} (hq : q ∈ cube d n) {T : Finset (Fin n)}
    (hT : T.card = d + 1) (y : Fin (d + 1) → ℝ) (hy : y ⬝ᵥ y = 1) :
    pointWidth q ^ 2 / (2 * ((d : ℝ) + 1)) ≤ quad (lift q) T y := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hx0 := point_nonneg q
  have hx1 := point_le_one hd hq
  have hxT := point_le q hT
  set x := pointWidth q
  set a : Fin d → ℝ := fun i => y i.succ with ha
  have hya : y 0 ^ 2 + a ⬝ᵥ a = 1 := by
    rw [← hy]; simp [dotProduct, Fin.sum_univ_succ, ha, sq]
  have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
  rcases le_or_gt (1 / ((d : ℝ) + 1)) (a ⬝ᵥ a) with h | h
  · -- the direction part is not small: two points of `T` are far apart in the direction `a`
    have hpos : 0 < a ⬝ᵥ a := lt_of_lt_of_le (by positivity) h
    obtain ⟨u, hu, hmax⟩ := T.exists_max_image (fun j => a ⬝ᵥ q j) hTne
    obtain ⟨v, hv, hmin⟩ := T.exists_min_image (fun j => a ⬝ᵥ q j) hTne
    set r := √(a ⬝ᵥ a) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hpos
    have hrr : r * r = a ⬝ᵥ a := Real.mul_self_sqrt hpos.le
    have huv : 0 ≤ a ⬝ᵥ q u - a ⬝ᵥ q v := sub_nonneg.2 (hmax v hv)
    have hD : r * x ≤ a ⬝ᵥ q u - a ⬝ᵥ q v := by
      have h1 : slabWidth q T ≤ (a ⬝ᵥ q u - a ⬝ᵥ q v) / r := by
        refine slab_le q T (a := r⁻¹ • a) (b := -((a ⬝ᵥ q u + a ⬝ᵥ q v) / 2 / r)) (by positivity) ?_ fun j hj => ?_
        · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hrr]; field_simp
        · have e : (r⁻¹ • a) ⬝ᵥ q j + -((a ⬝ᵥ q u + a ⬝ᵥ q v) / 2 / r) =
              (a ⬝ᵥ q j - (a ⬝ᵥ q u + a ⬝ᵥ q v) / 2) / r := by
            rw [smul_dotProduct, smul_eq_mul]; field_simp; ring
          have h2 : a ⬝ᵥ q j ≤ a ⬝ᵥ q u := hmax j hj
          have h3 : a ⬝ᵥ q v ≤ a ⬝ᵥ q j := hmin j hj
          rw [e, abs_div, abs_of_pos hr0, div_right_comm]
          exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hr0.le
      have h2 := hxT.trans h1
      rw [le_div_iff₀ hr0] at h2
      linarith
    have hdiff : y ⬝ᵥ column (lift q) u - y ⬝ᵥ column (lift q) v = a ⬝ᵥ q u - a ⬝ᵥ q v := by
      rw [dot_lift, dot_lift, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [ha]; ring
    have h4 : (a ⬝ᵥ q u - a ⬝ᵥ q v) ^ 2 / 2 ≤ quad (lift q) T y := by
      rcases eq_or_ne u v with rfl | hne
      · rw [sub_self]; simpa using quad_nonneg (lift q) T y
      · have h5 : quad (lift q) {u, v} y ≤ quad (lift q) T y := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
          intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hz
          · exact hu
          · rw [Finset.mem_singleton.1 hz]; exact hv
        refine le_trans ?_ h5
        rw [quad, Finset.sum_pair hne, ← hdiff]
        nlinarith [sq_nonneg (y ⬝ᵥ column (lift q) u + y ⬝ᵥ column (lift q) v)]
    refine le_trans ?_ h4
    have h6 : (r * x) ^ 2 ≤ (a ⬝ᵥ q u - a ⬝ᵥ q v) ^ 2 := pow_le_pow_left₀ (by positivity) hD 2
    have h7 : (r * x) ^ 2 = (a ⬝ᵥ a) * x ^ 2 := by rw [← hrr]; ring
    have h8 : 1 / ((d : ℝ) + 1) * x ^ 2 ≤ (a ⬝ᵥ a) * x ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg x)
    calc x ^ 2 / (2 * ((d : ℝ) + 1)) = 1 / ((d : ℝ) + 1) * x ^ 2 / 2 := by field_simp
      _ ≤ (a ⬝ᵥ q u - a ⬝ᵥ q v) ^ 2 / 2 := by linarith
  · -- the direction part is small: every term is large
    have hb : (d : ℝ) / (d + 1) < y 0 ^ 2 := by
      have : (d : ℝ) / (d + 1) = 1 - 1 / (d + 1) := by field_simp; ring
      rw [this]; linarith
    have hterm : ∀ j ∈ T, (d : ℝ) / (4 * (d + 1)) ≤ (y ⬝ᵥ column (lift q) j) ^ 2 := by
      intro j _
      rw [dot_lift]
      set t := ∑ i, y i.succ * (q j i - 1 / 2) with ht
      have h1 : t ^ 2 ≤ (a ⬝ᵥ a) * (d / 4) := by
        calc t ^ 2 ≤ (∑ i, a i ^ 2) * ∑ i, (q j i - 1 / 2) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ ≤ (a ⬝ᵥ a) * (d / 4) := by
            have : ∑ i, a i ^ 2 = a ⬝ᵥ a := Finset.sum_congr rfl fun i _ => sq _
            rw [this]
            exact mul_le_mul_of_nonneg_left (center_sq_le hq j) (dot_self_nonneg a)
      have h2 : (a ⬝ᵥ a) * (d / 4) ≤ 1 / ((d : ℝ) + 1) * (d / 4) :=
        mul_le_mul_of_nonneg_right h.le (by positivity)
      have h3 : 1 / ((d : ℝ) + 1) * (d / 4) = (d : ℝ) / (d + 1) / 4 := by ring
      have h4 : (d : ℝ) / (4 * (d + 1)) = (d : ℝ) / (d + 1) / 4 := by field_simp
      have h5 : t ^ 2 ≤ (y 0 / 2) ^ 2 := by nlinarith
      have h6 : |t| ≤ |y 0| / 2 := by
        have := sq_le_sq.1 h5
        rwa [abs_div, abs_two] at this
      have h7 : |y 0| / 2 ≤ |y 0 + t| := by
        have : |y 0| ≤ |y 0 + t| + |t| := by
          calc |y 0| = |(y 0 + t) - t| := by rw [add_sub_cancel_right]
            _ ≤ _ := abs_sub _ _
        linarith
      have h8 : (|y 0| / 2) ^ 2 ≤ |y 0 + t| ^ 2 := pow_le_pow_left₀ (by positivity) h7 2
      rw [sq_abs, div_pow, sq_abs] at h8
      rw [h4]; linarith
    have h1 := Finset.card_nsmul_le_sum _ _ _ hterm
    rw [hT, nsmul_eq_mul] at h1
    refine le_trans ?_ h1
    have h2 : ((d + 1 : ℕ) : ℝ) * ((d : ℝ) / (4 * (d + 1))) = d / 4 := by push_cast; field_simp
    rw [h2, div_le_iff₀ (by positivity)]
    have h3 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
    nlinarith

theorem cauchy_schwarz (u v : Fin k → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simpa only [dotProduct, ← sq] using this

theorem frame_of_points (hd : 1 ≤ d) (hn : d + 1 ≤ n) (q : Fin n → Fin d → ℝ) (hq : q ∈ cube d n) :
    ∃ F ∈ parseval (d + 1) n,
      2 * pointWidth q ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) + 4) * n) ≤ sigma (d + 1) F := by
  have hd' : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rcases (point_nonneg q).eq_or_lt with h0 | h0
  · obtain ⟨F, hF⟩ := parseval_ne hn
    refine ⟨F, hF, ?_⟩
    rw [← h0]
    simpa using le_sigma hn F fun T _ => least_nonneg F T
  set x := pointWidth q
  have hz : ∀ T : Finset (Fin n), T.card = d + 1 → ∀ z : Fin (d + 1) → ℝ,
      x ^ 2 / (2 * ((d : ℝ) + 1)) * (z ⬝ᵥ z) ≤ quad (lift q) T z := fun T hT z =>
    (mul_le_mul_of_nonneg_right (le_least (by omega) _ _ (lift_quad_ge hd hq hT)) (dot_self_nonneg z)).trans
      (least_mul_le (lift q) T z)
  obtain ⟨T₀, hT₀⟩ := exists_card_eq hn
  obtain ⟨A, hA⟩ := exists_whitening (lift q) fun z hz0 =>
    lt_of_lt_of_le (mul_pos (by positivity) (dot_self_pos hz0))
      ((hz T₀ hT₀ z).trans (quad_mono _ (Finset.subset_univ _) z))
  refine ⟨A * lift q, hA, le_sigma hn _ fun T hT => le_least (by omega) _ _ fun y hy => ?_⟩
  have hquad : ∀ S : Finset (Fin n), quad (A * lift q) S y = quad (lift q) S (y ᵥ* A) := fun S =>
    Finset.sum_congr rfl fun j _ => by rw [← vecMul_apply, ← vecMul_apply, vecMul_vecMul]
  have h1 : 1 ≤ (n : ℝ) * ((d + 4) / 4) * ((y ᵥ* A) ⬝ᵥ (y ᵥ* A)) := by
    calc (1 : ℝ) = quad (lift q) Finset.univ (y ᵥ* A) := by rw [← hquad, quad_univ_parseval hA, hy]
      _ ≤ ∑ _j : Fin n, ((d : ℝ) + 4) / 4 * ((y ᵥ* A) ⬝ᵥ (y ᵥ* A)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (cauchy_schwarz _ _).trans ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (dot_self_nonneg _)
        have h2 : column (lift q) j ⬝ᵥ column (lift q) j = 1 + ∑ i, (q j i - 1 / 2) ^ 2 := by
          simp [dotProduct, Fin.sum_univ_succ, column, lift, sq]
        rw [h2]; linarith [center_sq_le hq j]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hquad]
  refine le_trans ?_ (hz T hT (y ᵥ* A))
  set Z := (y ᵥ* A) ⬝ᵥ (y ᵥ* A)
  have h3 : 4 / ((n : ℝ) * (d + 4)) ≤ Z := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  calc 2 * x ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) + 4) * n) =
        x ^ 2 / (2 * ((d : ℝ) + 1)) * (4 / ((n : ℝ) * (d + 4))) := by field_simp; ring
    _ ≤ x ^ 2 / (2 * ((d : ℝ) + 1)) * Z := mul_le_mul_of_nonneg_left h3 (by positivity)

/-! ### The comparison -/

theorem strip_lower (hd : 1 ≤ d) (hn : d + 1 ≤ n) :
    2 * w d n ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) + 4) * n) ≤ Sig (d + 1) n (d + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set D := ((d : ℝ) + 1) * ((d : ℝ) + 4) * n with hD
  have hD0 : 0 < D := by positivity
  have h1 : ∀ q ∈ cube d n, pointWidth q ^ 2 ≤ Sig (d + 1) n (d + 1) * D / 2 := fun q hq => by
    obtain ⟨F, hF, h⟩ := frame_of_points hd hn q hq
    have h2 := h.trans (le_Sig (by omega) hF)
    rw [div_le_iff₀ hD0] at h2
    linarith
  have h2 : w d n ≤ √(Sig (d + 1) n (d + 1) * D / 2) :=
    csSup_le ((cube_nonempty d n).image _) (by rintro _ ⟨q, hq, rfl⟩; exact Real.le_sqrt_of_sq_le (h1 q hq))
  have h3 : 0 ≤ w d n := Real.sSup_nonneg (by rintro _ ⟨q, -, rfl⟩; exact point_nonneg q)
  obtain ⟨q₀, hq₀⟩ := cube_nonempty d n
  have h4 : w d n ^ 2 ≤ Sig (d + 1) n (d + 1) * D / 2 := by
    calc w d n ^ 2 ≤ √(Sig (d + 1) n (d + 1) * D / 2) ^ 2 := pow_le_pow_left₀ h3 h2 2
      _ = _ := Real.sq_sqrt ((sq_nonneg _).trans (h1 q₀ hq₀))
  rw [div_le_iff₀ hD0]; linarith

theorem strip_upper (hd : 1 ≤ d) (hn : 2 * (d + 1) ^ 2 ≤ n) :
    Sig (d + 1) n (d + 1) ≤ 2 * ((d : ℝ) + 1) ^ 2 * w d ⌈(n : ℝ) / (2 * ((d : ℝ) + 1))⌉₊ ^ 2 / n :=
  Sig_le (by positivity) fun F hF => width_bound hd hn F hF

theorem two_rows (hn : 8 ≤ n) :
    1 / (5 * (n : ℝ) * ((n : ℝ) - 1) ^ 2) ≤ Sig 2 n 2 ∧ Sig 2 n 2 ≤ 2048 / (n : ℝ) ^ 3 := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) ≠ 0 := by linarith
  constructor
  · have h := strip_lower (d := 1) (n := n) (le_refl 1) (by omega)
    rw [w_line (by omega)] at h
    refine le_trans (le_of_eq ?_) h
    push_cast; field_simp; norm_num
  · have h := Sig_ceiling (k := 2) (s := 2) (n := n) (le_refl 2) (by omega)
    refine h.trans (le_of_eq ?_)
    norm_num

end StripErasureProof
