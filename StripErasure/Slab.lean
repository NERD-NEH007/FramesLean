import StripErasure.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Facts about `slabWidth`, `pointWidth` and `w`: attainment, lists with a repeated point, and the line.
-/
namespace StripErasureProof
open Matrix StripErasure

variable {k d n s : ℕ}

/-- The set of admissible widths in `slabWidth`. -/
def widths (q : Fin n → Fin d → ℝ) (T : Finset (Fin n)) : Set ℝ :=
  {x : ℝ | 0 ≤ x ∧ ∃ (a : Fin d → ℝ) (b : ℝ), a ⬝ᵥ a = 1 ∧ ∀ j ∈ T, |a ⬝ᵥ q j + b| ≤ x / 2}

theorem slab_nonneg (q : Fin n → Fin d → ℝ) (T : Finset (Fin n)) : 0 ≤ slabWidth q T :=
  Real.sInf_nonneg fun _ hx => hx.1

theorem slab_le (q : Fin n → Fin d → ℝ) (T : Finset (Fin n)) {x b : ℝ} {a : Fin d → ℝ} (hx : 0 ≤ x)
    (ha : a ⬝ᵥ a = 1) (h : ∀ j ∈ T, |a ⬝ᵥ q j + b| ≤ x / 2) : slabWidth q T ≤ x :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hx, a, b, ha, h⟩

theorem widths_nonempty (hd : 1 ≤ d) (q : Fin n → Fin d → ℝ) (T : Finset (Fin n)) : (widths q T).Nonempty := by
  obtain ⟨a, ha⟩ := exists_unit hd
  refine ⟨2 * ∑ j ∈ T, |a ⬝ᵥ q j|,
    mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => abs_nonneg _), a, 0, ha, fun j hj => ?_⟩
  rw [add_zero, mul_div_cancel_left₀ _ (two_ne_zero)]
  exact Finset.single_le_sum (f := fun j => |a ⬝ᵥ q j|) (fun _ _ => abs_nonneg _) hj

theorem abs_dot_le (a p : Fin d → ℝ) (ha : a ⬝ᵥ a = 1) : |a ⬝ᵥ p| ≤ ∑ i, |p i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h := sq_le_dot_self a i
  rw [ha] at h
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ((sq_le_one_iff_abs_le_one _).1 h)

theorem slab_attained (hd : 1 ≤ d) (q : Fin n → Fin d → ℝ) (T : Finset (Fin n)) :
    ∃ (a : Fin d → ℝ) (b : ℝ), a ⬝ᵥ a = 1 ∧ ∀ j ∈ T, |a ⬝ᵥ q j + b| ≤ slabWidth q T / 2 := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · obtain ⟨a, ha⟩ := exists_unit hd
    exact ⟨a, 0, ha, by simp⟩
  obtain ⟨x₀, hx₀, a₀, b₀, ha₀, h₀⟩ := widths_nonempty hd q T
  set B := x₀ / 2 + ∑ i, |q j₀ i| with hB
  set K : Set ((Fin d → ℝ) × ℝ × ℝ) :=
    {z | z.1 ⬝ᵥ z.1 = 1} ∩ {z | 0 ≤ z.2.2} ∩ {z | z.2.2 ≤ x₀} ∩ ⋂ j ∈ T, {z | |z.1 ⬝ᵥ q j + z.2.1| ≤ z.2.2 / 2} with hK
  have hKc : IsCompact K := by
    refine IsCompact.of_isClosed_subset
      ((isCompact_unit d).prod ((isCompact_Icc (a := -B) (b := B)).prod (isCompact_Icc (a := 0) (b := x₀)))) ?_ ?_
    · refine (((isClosed_eq ?_ continuous_const).inter (isClosed_le continuous_const ?_)).inter
        (isClosed_le ?_ continuous_const)).inter (isClosed_biInter fun j _ => isClosed_le ?_ ?_)
      all_goals (try simp only [dotProduct]); fun_prop
    · rintro ⟨a, b, x⟩ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      simp only [Set.mem_ofPred_eq] at h1 h2 h3
      have h5 : |a ⬝ᵥ q j₀ + b| ≤ x / 2 := Set.mem_iInter₂.1 h4 j₀ hj₀
      have h6 := abs_dot_le a (q j₀) h1
      refine ⟨h1, abs_le.1 ?_, h2, h3⟩
      calc |b| = |(a ⬝ᵥ q j₀ + b) - a ⬝ᵥ q j₀| := by rw [add_sub_cancel_left]
        _ ≤ |a ⬝ᵥ q j₀ + b| + |a ⬝ᵥ q j₀| := abs_sub _ _
        _ ≤ B := by rw [hB]; linarith
  have hne : K.Nonempty := ⟨(a₀, b₀, x₀), ⟨⟨ha₀, hx₀⟩, le_refl x₀⟩, Set.mem_iInter₂.2 h₀⟩
  obtain ⟨⟨a, b, x⟩, hz, hm⟩ := hKc.exists_isMinOn hne
    (f := fun z : (Fin d → ℝ) × ℝ × ℝ => z.2.2) (by fun_prop)
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hz
  refine ⟨a, b, h1, fun j hj => (show |a ⬝ᵥ q j + b| ≤ x / 2 from Set.mem_iInter₂.1 h4 j hj).trans ?_⟩
  refine div_le_div_of_nonneg_right (le_csInf (widths_nonempty hd q T) ?_) zero_le_two
  rintro x' ⟨h5, a', b', h6, h7⟩
  rcases le_total x' x₀ with h | h
  · exact hm (show (a', b', x') ∈ K from ⟨⟨⟨h6, h5⟩, h⟩, Set.mem_iInter₂.2 h7⟩)
  · exact (show x ≤ x₀ from h3).trans h

theorem point_nonneg (q : Fin n → Fin d → ℝ) : 0 ≤ pointWidth q := Real.iInf_nonneg fun T => slab_nonneg q T.1

theorem point_le (q : Fin n → Fin d → ℝ) {T : Finset (Fin n)} (hT : T.card = d + 1) :
    pointWidth q ≤ slabWidth q T :=
  ciInf_le (Set.finite_range fun T : {T : Finset (Fin n) // T.card = d + 1} => slabWidth q T.1).bddBelow ⟨T, hT⟩

theorem le_point (hn : d + 1 ≤ n) (q : Fin n → Fin d → ℝ) {c : ℝ}
    (h : ∀ T : Finset (Fin n), T.card = d + 1 → c ≤ slabWidth q T) : c ≤ pointWidth q := by
  obtain ⟨T, hT⟩ := exists_card_eq hn
  have : Nonempty {T : Finset (Fin n) // T.card = d + 1} := ⟨⟨T, hT⟩⟩
  exact le_ciInf fun T => h T.1 T.2

theorem point_attained (hn : d + 1 ≤ n) (q : Fin n → Fin d → ℝ) :
    ∃ T : Finset (Fin n), T.card = d + 1 ∧ slabWidth q T = pointWidth q := by
  obtain ⟨T, hT⟩ := exists_card_eq hn
  have : Nonempty {T : Finset (Fin n) // T.card = d + 1} := ⟨⟨T, hT⟩⟩
  obtain ⟨T, hT⟩ := exists_eq_ciInf_of_finite (f := fun T : {T : Finset (Fin n) // T.card = d + 1} => slabWidth q T.1)
  exact ⟨T.1, T.2, hT⟩

/-- For too few points there is nothing to choose, and `pointWidth` is the junk value `0`. -/
theorem point_eq_zero_of_lt (hn : n < d + 1) (q : Fin n → Fin d → ℝ) : pointWidth q = 0 := by
  have : IsEmpty {T : Finset (Fin n) // T.card = d + 1} := ⟨fun T => by
    have := Finset.card_le_univ T.1
    rw [T.2, Fintype.card_fin] at this; omega⟩
  rw [pointWidth, Real.iInf_of_isEmpty]

theorem slab_le_one (hd : 1 ≤ d) {q : Fin n → Fin d → ℝ} (hq : q ∈ cube d n) (T : Finset (Fin n)) :
    slabWidth q T ≤ 1 := by
  refine slab_le q T (a := Pi.single ⟨0, hd⟩ 1) (b := -(1 / 2)) zero_le_one (by simp) fun j _ => ?_
  rw [single_dotProduct, one_mul]
  obtain ⟨h1, h2⟩ := hq j ⟨0, hd⟩
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem point_le_one (hd : 1 ≤ d) {q : Fin n → Fin d → ℝ} (hq : q ∈ cube d n) : pointWidth q ≤ 1 := by
  by_cases hn : d + 1 ≤ n
  · obtain ⟨T, hT⟩ := exists_card_eq hn
    exact (point_le q hT).trans (slab_le_one hd hq T)
  · rw [point_eq_zero_of_lt (not_le.1 hn)]; exact zero_le_one

theorem le_w (hd : 1 ≤ d) {q : Fin n → Fin d → ℝ} (hq : q ∈ cube d n) : pointWidth q ≤ w d n :=
  le_csSup ⟨1, by rintro _ ⟨p, hp, rfl⟩; exact point_le_one hd hp⟩ ⟨q, hq, rfl⟩

theorem cube_nonempty (d n : ℕ) : (cube d n).Nonempty := ⟨fun _ _ => 0, fun _ _ => ⟨le_refl _, zero_le_one⟩⟩

/-! ### Repeated points -/

/-- Neither `1 ≤ d` nor `d + 1 ≤ n` is needed. -/
theorem point_eq_zero_of_repeat (q : Fin n → Fin d → ℝ) {i j : Fin n} (hij : i ≠ j) (h : q i = q j) :
    pointWidth q = 0 := by
  rcases Nat.lt_or_ge n (d + 1) with hn | hn
  · exact point_eq_zero_of_lt hn q
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨T, -, hT⟩ := point_attained hn q
    rw [← hT, slabWidth]
    convert Real.sInf_empty
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨-, a, b, ha, -⟩
    simp at ha
  obtain ⟨T, hTs, -, hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ ({i, j} : Finset (Fin n)))
    (n := d + 1) (by rw [Finset.card_pair hij]; omega) (by simpa using hn)
  have hi : i ∈ T := hTs (by simp)
  have hj : j ∈ T := hTs (by simp)
  let R := (T.erase i).erase j
  have hR : R.card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, hj⟩), Finset.card_erase_of_mem hi, hT]; omega
  let f : (Fin d → ℝ) →ₗ[ℝ] (R → ℝ) := Matrix.mulVecLin (Matrix.of fun (l : R) (m : Fin d) => q l.1 m - q i m)
  have hker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hR]; omega)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hp := dot_self_pos hv0
  have horth : ∀ l ∈ T, v ⬝ᵥ q l = v ⬝ᵥ q i := fun l hl => by
    by_cases h1 : l = i
    · rw [h1]
    by_cases h2 : l = j
    · rw [h2, h]
    have h3 := congrFun (LinearMap.mem_ker.1 hv) ⟨l, Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hl⟩⟩⟩
    have h4 : (fun m => q l m - q i m) ⬝ᵥ v = 0 := h3
    rw [dotProduct_comm, show (fun m => q l m - q i m) = q l - q i from rfl, dotProduct_sub] at h4
    exact sub_eq_zero.1 h4
  refine le_antisymm ((point_le q hT).trans (slab_le q T (a := (√(v ⬝ᵥ v))⁻¹ • v)
    (b := -((√(v ⬝ᵥ v))⁻¹ * (v ⬝ᵥ q i))) (le_refl 0) ?_ fun l hl => ?_)) (point_nonneg q)
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · rw [smul_dotProduct, smul_eq_mul, horth l hl, add_neg_cancel]; simp

/-! ### The line -/

theorem mul_gap_le {f : Fin n → ℝ} (hn : 1 ≤ n) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) {δ : ℝ}
    (h : ∀ i j, i ≠ j → δ ≤ |f i - f j|) : ((n : ℝ) - 1) * δ ≤ 1 := by
  have hm := Tuple.monotone_sort f
  set g := f ∘ Tuple.sort f with hg
  have key : ∀ (m : ℕ) (hm : m < n), m * δ ≤ g ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; rw [Nat.cast_zero, zero_mul]; exact (hf _).1
    | succ m ih =>
      intro hm'
      have h1 := ih (by omega)
      have h2 : g ⟨m, by omega⟩ ≤ g ⟨m + 1, hm'⟩ := hm (Fin.mk_le_mk.2 (Nat.le_succ m))
      have h3 := h (Tuple.sort f ⟨m + 1, hm'⟩) (Tuple.sort f ⟨m, by omega⟩)
        (fun h => by simpa using (Tuple.sort f).injective h)
      have h4 : δ ≤ g ⟨m + 1, hm'⟩ - g ⟨m, by omega⟩ := by
        have h5 : |g ⟨m + 1, hm'⟩ - g ⟨m, by omega⟩| = g ⟨m + 1, hm'⟩ - g ⟨m, by omega⟩ := abs_of_nonneg (by linarith)
        rw [← h5]; exact h3
      push_cast
      linarith
  have h1 := key (n - 1) (by omega)
  rw [Nat.cast_sub hn, Nat.cast_one] at h1
  exact h1.trans (hf _).2

theorem slab_pair_le (q : Fin n → Fin 1 → ℝ) (i j : Fin n) : slabWidth q {i, j} ≤ |q i 0 - q j 0| := by
  refine slab_le q _ (a := fun _ => 1) (b := -((q i 0 + q j 0) / 2)) (abs_nonneg _) (by simp [dotProduct])
    fun l hl => ?_
  have e : ∀ l, (fun _ => 1) ⬝ᵥ q l = q l 0 := fun l => by simp [dotProduct]
  rw [e]
  rcases Finset.mem_insert.1 hl with rfl | hl
  · rw [show q l 0 + -((q l 0 + q j 0) / 2) = (q l 0 - q j 0) / 2 by ring, abs_div, abs_two]
  · rw [Finset.mem_singleton.1 hl, show q j 0 + -((q i 0 + q j 0) / 2) = -((q i 0 - q j 0) / 2) by ring, abs_neg,
      abs_div, abs_two]

theorem le_slab_pair (q : Fin n → Fin 1 → ℝ) (i j : Fin n) : |q i 0 - q j 0| ≤ slabWidth q {i, j} := by
  refine le_csInf (widths_nonempty (le_refl 1) q _) ?_
  rintro x ⟨-, a, b, ha, h⟩
  have h1 := h i (by simp)
  have h2 := h j (by simp)
  simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at ha h1 h2
  have h3 : |a 0| = 1 := by
    have : |a 0| * |a 0| = 1 := by rw [abs_mul_abs_self]; exact ha
    nlinarith [abs_nonneg (a 0)]
  calc |q i 0 - q j 0| = |a 0| * |q i 0 - q j 0| := by rw [h3, one_mul]
    _ = |(a 0 * q i 0 + b) - (a 0 * q j 0 + b)| := by rw [← abs_mul]; congr 1; ring
    _ ≤ |a 0 * q i 0 + b| + |a 0 * q j 0 + b| := abs_sub _ _
    _ ≤ x := by linarith

theorem w_line (hn : 2 ≤ n) : w 1 n = 1 / ((n : ℝ) - 1) := by
  have hn' : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine le_antisymm (csSup_le ((cube_nonempty 1 n).image _) ?_) ?_
  · rintro _ ⟨q, hq, rfl⟩
    rw [le_div_iff₀ hn', mul_comm]
    exact mul_gap_le (f := fun i => q i 0) (by omega) (fun i => hq i 0) fun i j hij =>
      (point_le q (Finset.card_pair hij)).trans (slab_pair_le q i j)
  · refine le_trans ?_ (le_w (le_refl 1) (q := fun j _ => (j : ℝ) / ((n : ℝ) - 1)) fun j _ => ⟨by positivity, ?_⟩)
    · refine le_point hn _ fun T hT => ?_
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hT
      refine le_trans ?_ (le_slab_pair _ i j)
      rw [← sub_div, abs_div, abs_of_pos hn']
      refine div_le_div_of_nonneg_right ?_ hn'.le
      have h : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.2 fun h => hij (Fin.ext (by exact_mod_cast h)))
      exact_mod_cast h
    · rw [div_le_one hn']
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
      linarith

end StripErasureProof
