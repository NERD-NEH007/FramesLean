import StripErasure.Basic
import Mathlib.Combinatorics.Pigeonhole

/-!
The light columns of one chart, the ceiling `32 k³ s³ / n³`, and the frame of three equally spaced columns.
-/
namespace StripErasureProof
open Matrix StripErasure

variable {k d n s : ℕ}

/-- At least `n / (2 k)` columns are light and have their largest entry in the same row. -/
theorem light_chart (hk : 1 ≤ k) (hn : 1 ≤ n) {F : Matrix (Fin k) (Fin n) ℝ} (hF : F ∈ parseval k n) :
    ∃ (i₀ : Fin k) (J : Finset (Fin n)), (n : ℝ) ≤ 2 * k * J.card ∧
      ∀ j ∈ J, column F j ⬝ᵥ column F j ≤ 2 * k / n ∧ ∀ i, |F i j| ≤ |F i₀ j| := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  classical
  choose g hg using fun j : Fin n => Finite.exists_max fun i : Fin k => |F i j|
  set L := Finset.univ.filter fun j : Fin n => column F j ⬝ᵥ column F j ≤ 2 * k / n with hL
  have hcard : (L.card : ℝ) +
      (Finset.univ.filter fun j : Fin n => ¬ column F j ⬝ᵥ column F j ≤ 2 * k / n).card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun j : Fin n => column F j ⬝ᵥ column F j ≤ 2 * k / n)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact (Nat.cast_add _ _).symm.trans (congrArg Nat.cast this)
  set H := Finset.univ.filter fun j : Fin n => ¬ column F j ⬝ᵥ column F j ≤ 2 * k / n with hH
  have h1 : (H.card : ℝ) * (2 * k / n) ≤ k := by
    calc (H.card : ℝ) * (2 * k / n) = ∑ _j ∈ H, (2 * k / n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ H, column F j ⬝ᵥ column F j :=
          Finset.sum_le_sum fun j hj => (not_le.1 (Finset.mem_filter.1 hj).2).le
      _ ≤ ∑ j, column F j ⬝ᵥ column F j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => dot_self_nonneg _
      _ = k := sum_col hF
  have h2 : 2 * (H.card : ℝ) ≤ n := by
    rw [mul_div_assoc', div_le_iff₀ hn'] at h1
    have : k * (2 * (H.card : ℝ)) ≤ k * n := by linarith
    exact le_of_mul_le_mul_left this hk'
  obtain ⟨i₀, -, hi⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := L) (t := Finset.univ) (f := g)
    (b := (L.card : ℝ) / k) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty (by
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hk'.ne'])
  refine ⟨i₀, L.filter fun j => g j = i₀, ?_, fun j hj => ?_⟩
  · rw [div_le_iff₀ hk'] at hi
    linarith
  · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hj
    exact ⟨(Finset.mem_filter.1 h3).2, fun i => h4 ▸ hg j i⟩

/-- The entry in a dominated row is a multiple of the dominating entry; a zero column needs no separate case. -/
theorem entry_eq_mul {a b : ℝ} (h : |a| ≤ |b|) : a = b * (a / b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simpa using h
  · field_simp

theorem abs_div_le_one {a b : ℝ} (h : |a| ≤ |b|) : |a / b| ≤ 1 := by
  rw [abs_div]; exact div_le_one_of_le₀ h (abs_nonneg _)

/-- One of `L` equal cells of `[-1, 1]` holds `s` of at least `L * s` numbers. -/
theorem exists_cell {ι : Type*} (J : Finset ι) (p : ι → ℝ) (hp : ∀ j ∈ J, |p j| ≤ 1) {L : ℕ}
    (hL : 1 ≤ L) (hLs : L * s ≤ J.card) :
    ∃ T ⊆ J, T.card = s ∧ ∃ c : ℝ, ∀ j ∈ T, |p j - c| ≤ 1 / L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨y, hy, hs⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (s := J) (t := Finset.range L)
    (f := fun j => min ⌊(p j + 1) * L / 2⌋₊ (L - 1)) (n := s)
    (fun j _ => Finset.mem_range.2 (lt_of_le_of_lt (min_le_right _ _) (by omega))) ⟨0, Finset.mem_range.2 hL⟩
    (by rwa [Finset.card_range])
  obtain ⟨T, hT, hTs⟩ := Finset.exists_subset_card_eq hs
  refine ⟨T, hT.trans (Finset.filter_subset _ _), hTs, (2 * y + 1) / L - 1, fun j hj => ?_⟩
  obtain ⟨hjJ, hjy⟩ := Finset.mem_filter.1 (hT hj)
  obtain ⟨h1, h2⟩ := abs_le.1 (hp j hjJ)
  have hy' := Finset.mem_range.1 hy
  have h0 : 0 ≤ (p j + 1) * L / 2 := by have : 0 ≤ p j + 1 := by linarith
                                        positivity
  have h3 : (y : ℝ) ≤ (p j + 1) * L / 2 := by
    refine le_trans ?_ (Nat.floor_le h0)
    exact_mod_cast hjy ▸ min_le_left _ _
  have h4 : (p j + 1) * L / 2 ≤ y + 1 := by
    rcases le_total ⌊(p j + 1) * L / 2⌋₊ (L - 1) with h | h
    · rw [min_eq_left h] at hjy
      rw [← hjy]; exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_right h] at hjy
      have : (y : ℝ) + 1 = L := by have : y + 1 = L := by omega
                                   exact_mod_cast this
      rw [this]; nlinarith
  have h5 : p j - ((2 * y + 1) / L - 1) = ((p j + 1) * L / 2 - y - 1 / 2) * (2 / L) := by field_simp; ring
  rw [h5, abs_mul, abs_of_pos (show (0 : ℝ) < 2 / L by positivity)]
  calc |(p j + 1) * L / 2 - y - 1 / 2| * (2 / L) ≤ 1 / 2 * (2 / L) :=
        mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
    _ = 1 / L := by ring

theorem least_empty (hk : 1 ≤ k) (F : Matrix (Fin k) (Fin n) ℝ) : leastSq F ∅ = 0 := by
  obtain ⟨y, hy⟩ := exists_unit hk
  exact le_antisymm ((least_le_unit F ∅ hy).trans (by simp [quad])) (least_nonneg F ∅)

/-- The vector with entry `1` at `i₁`, entry `-c` at `i₀` and zeros elsewhere. -/
noncomputable def pairVec (i₁ i₀ : Fin k) (c : ℝ) : Fin k → ℝ := Pi.single i₁ 1 + Pi.single i₀ (-c)

theorem pairVec_dot (i₁ i₀ : Fin k) (c : ℝ) (v : Fin k → ℝ) : pairVec i₁ i₀ c ⬝ᵥ v = v i₁ - c * v i₀ := by
  rw [pairVec, add_dotProduct, single_dotProduct, single_dotProduct]; ring

theorem pairVec_self {i₁ i₀ : Fin k} (hi : i₁ ≠ i₀) (c : ℝ) : 1 ≤ pairVec i₁ i₀ c ⬝ᵥ pairVec i₁ i₀ c := by
  have h1 : pairVec i₁ i₀ c i₁ = 1 := by simp [pairVec, hi]
  have h0 : pairVec i₁ i₀ c i₀ = -c := by simp [pairVec, hi.symm]
  rw [pairVec_dot, h1, h0]; nlinarith [mul_self_nonneg c]

/-- The ceiling, without the hypothesis `k ≤ s`. -/
theorem ceiling (hk : 2 ≤ k) (hsn : 2 * k * s ≤ n) (F : Matrix (Fin k) (Fin n) ℝ) (hF : F ∈ parseval k n) :
    ∃ T : Finset (Fin n), T.card = s ∧ leastSq F T ≤ 32 * (k : ℝ) ^ 3 * (s : ℝ) ^ 3 / (n : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨∅, rfl, by rw [least_empty (by omega)]; positivity⟩
  have hn : 1 ≤ n := by nlinarith [Nat.mul_pos (show 0 < 2 * k by omega) hs]
  obtain ⟨i₀, J, hJ, hlight⟩ := light_chart (by omega) hn hF
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsJ : s ≤ J.card := by
    have h1 : n ≤ 2 * k * J.card := by exact_mod_cast hJ
    exact Nat.le_of_mul_le_mul_left (hsn.trans h1) (by omega)
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  obtain ⟨i₁, hi⟩ := exists_ne i₀
  have hL : 1 ≤ J.card / s := (Nat.one_le_div_iff hs).2 hsJ
  have hL' : (0 : ℝ) < (J.card / s : ℕ) := by exact_mod_cast hL
  obtain ⟨T, hTJ, hTs, c, hc⟩ := exists_cell J (fun j => F i₁ j / F i₀ j)
    (fun j hj => abs_div_le_one ((hlight j hj).2 i₁)) hL (Nat.div_mul_le_self J.card s)
  refine ⟨T, hTs, least_le_of F T (pairVec_self hi c) ?_⟩
  have hw : 1 / ((J.card / s : ℕ) : ℝ) ≤ 4 * k * s / n := by
    have h1 : (J.card : ℝ) ≤ 2 * (J.card / s : ℕ) * s := by
      have h2 : J.card < J.card / s * s + s := Nat.lt_div_mul_add hs
      have h3 : J.card ≤ 2 * (J.card / s) * s := by nlinarith
      exact_mod_cast h3
    rw [div_le_div_iff₀ hL' hn']
    nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * k by positivity)]
  have hterm : ∀ j ∈ T, (pairVec i₁ i₀ c ⬝ᵥ column F j) ^ 2 ≤ 2 * k / n * (4 * k * s / n) ^ 2 := by
    intro j hj
    have h1 := (hlight j (hTJ hj)).1
    have h2 := entry_eq_mul ((hlight j (hTJ hj)).2 i₁)
    have h3 : pairVec i₁ i₀ c ⬝ᵥ column F j = F i₀ j * (F i₁ j / F i₀ j - c) := by
      rw [pairVec_dot, mul_sub, ← h2, mul_comm (F i₀ j) c]; rfl
    rw [h3, mul_pow]
    refine mul_le_mul ((sq_le_dot_self (column F j) i₀).trans h1) ?_ (sq_nonneg _) (by positivity)
    exact sq_le_sq' (by linarith [abs_le.1 ((hc j hj).trans hw)]) ((abs_le.1 ((hc j hj).trans hw)).2)
  calc quad F T (pairVec i₁ i₀ c) ≤ T.card • (2 * k / n * (4 * k * s / n) ^ 2 : ℝ) :=
        Finset.sum_le_card_nsmul _ _ _ hterm
    _ = 32 * (k : ℝ) ^ 3 * (s : ℝ) ^ 3 / (n : ℝ) ^ 3 := by rw [hTs, nsmul_eq_mul]; field_simp; ring

/-- The ceiling for `Sig`, without the hypothesis `k ≤ s`. -/
theorem Sig_ceiling (hk : 2 ≤ k) (hsn : 2 * k * s ≤ n) :
    Sig k n s ≤ 32 * (k : ℝ) ^ 3 * (s : ℝ) ^ 3 / (n : ℝ) ^ 3 :=
  Sig_le (by positivity) fun F hF => by
    obtain ⟨T, hT, h⟩ := ceiling hk hsn F hF
    exact (sigma_le F hT).trans h

/-! ### Three equally spaced columns -/

theorem tri_parseval : triFrame ∈ parseval 2 3 := by
  have h6 : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  change triFrame * triFrameᵀ = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triFrame, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith

theorem tri_col (j : Fin 3) : triFrame 0 j ^ 2 + triFrame 1 j ^ 2 = 2 / 3 := by
  have h6 : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  fin_cases j <;> simp [triFrame] <;> nlinarith

theorem tri_sigma : sigma 2 triFrame = 1 / 3 := by
  refine le_antisymm ?_ (le_sigma (by norm_num) _ fun T hT => le_least (by norm_num) _ _ fun y hy => ?_)
  · refine (sigma_le triFrame (T := {1, 2}) (by decide)).trans (least_le_of _ _ (y := ![1, 0]) (by simp) ?_)
    have h6 : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
    rw [quad, Finset.sum_pair (by decide)]
    simp [dotProduct, Fin.sum_univ_two, column, triFrame]
    nlinarith
  · have h1 : Tᶜ.card = 1 := by rw [Finset.card_compl, hT, Fintype.card_fin]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h1
    have h2 : quad triFrame T y + (y ⬝ᵥ column triFrame j) ^ 2 = 1 := by
      rw [← hy, ← quad_univ_parseval tri_parseval y]
      have := Finset.sum_add_sum_compl T fun j => (y ⬝ᵥ column triFrame j) ^ 2
      rwa [hj, Finset.sum_singleton] at this
    have h3 := tri_col j
    simp only [dotProduct, Fin.sum_univ_two, column] at h2 hy
    nlinarith [sq_nonneg (y 0 * triFrame 1 j - y 1 * triFrame 0 j)]

end StripErasureProof
