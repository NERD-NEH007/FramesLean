import TieCount.Statement
import BalanceLaw.Proof
import RectangularCB.Index
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
Proofs of the statements pinned in `TieCount/Statement.lean`. Of the pinned files (this one and `BalanceLaw/Statement.lean`)
only the definitions are used here, never the placeholder theorems.

Notation: `P = F* F`, `Π_c = oblique F c`.

* Z1. At a tie every entry of `Π_c` in a row of `c` and a column outside `c` has modulus at least one
  (`one_le_norm_oblique`). So for leaves `i` on `c` and `j` on `d ≠ c` the entry `P i j` is at least both `P i i` and
  `P j j`: equality in Cauchy–Schwarz, columns `i`, `j` of `P` are proportional, and the frame is not full spark.
  The complementary bound is the same argument for `1 - P` and the columns that a weighted set misses.
* Z2. Balance alone forces the regular frame (`two_rows_balanced`). The balance law, tested in the direction of the
  regular frame (angles and logarithms of the column norms), bounds the least minor from below because `log sin` is
  concave; the product of the `n` consecutive minors bounds it from above; equality in the second bound is the regular
  frame.
* Z3. `K = P - J/n` is the Gram matrix of the centered points. A weighted set that meets no other weighted set is a
  centered simplex and all other points are farther out. So there is at most one such set, at most one point on no
  weighted set, and not both. A double count finishes.
-/
namespace TieCount.Proof
open Matrix BalanceLaw

section Leaf
variable {𝕂 : Type*} [RCLike 𝕂] {r n : ℕ}

/-! ### Column sets -/

/-- A column set of size `r` between `s` and `t`. -/
theorem exists_between {s t : Finset (Fin n)} (hst : s ⊆ t) (hs : s.card ≤ r) (ht : r ≤ t.card) :
    ∃ c : Fin r ↪o Fin n, (∀ i ∈ s, i ∈ Set.range c) ∧ ∀ i, i ∈ Set.range c → i ∈ t := by
  obtain ⟨u, hsu, hut, hu⟩ := Finset.exists_subsuperset_card_eq hst hs ht
  refine ⟨u.orderEmbOfFin hu, fun i hi => ?_, fun i hi => ?_⟩
  · rw [Finset.range_orderEmbOfFin]; exact hsu hi
  · rw [Finset.range_orderEmbOfFin] at hi; exact hut hi

theorem card_range (c : Fin r ↪o Fin n) [DecidablePred fun i => i ∈ Set.range c] :
    (Finset.univ.filter fun i => i ∈ Set.range c).card = r := by
  have : (Finset.univ.filter fun i => i ∈ Set.range c) = Finset.univ.map c.toEmbedding := by
    ext i; simp
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem card_range_compl (c : Fin r ↪o Fin n) [DecidablePred fun i => i ∉ Set.range c] :
    (Finset.univ.filter fun i => i ∉ Set.range c).card = n - r := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => i ∈ Set.range c)
  rw [card_range, Finset.card_univ, Fintype.card_fin] at h
  have e : (Finset.univ.filter fun i => i ∉ Set.range c).card =
    (Finset.univ.filter fun i => ¬ i ∈ Set.range c).card := by congr
  omega

/-- A positive least minor (or total weight one) needs `r ≤ n`. -/
theorem le_of_emb (c : Fin r ↪o Fin n) : r ≤ n := by
  simpa using Fintype.card_le_of_injective c c.injective

theorem exists_emb_of_tieWeight {F : Matrix (Fin r) (Fin n) 𝕂} {w : (Fin r ↪o Fin n) → ℝ}
    (hw : IsTieWeight F w) : ∃ c, w c ≠ 0 := by
  by_contra h
  push Not at h
  have := hw.2.1
  simp [h] at this

/-! ### Entries of the oblique projections -/

theorem oblique_apply_mem (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) (k : Fin r) (j : Fin n) :
    oblique F c (c k) j = ((F.submatrix id c)⁻¹ * F) k j := by
  rw [oblique, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single k]
  · rw [Proof.coord_apply, if_pos rfl, one_mul]
  · intro b _ hb
    rw [Proof.coord_apply, if_neg fun e => hb (c.injective e).symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ k) h

/-- On its own columns `Π_c` is the identity. -/
theorem oblique_apply_col (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) (h : (F.submatrix id c).det ≠ 0)
    {j : Fin n} (hj : j ∈ Set.range c) (i : Fin n) : oblique F c i j = if i = j then 1 else 0 := by
  obtain ⟨k, rfl⟩ := hj
  have := congrFun (congrFun (Proof.oblique_coord F c h) i) k
  rwa [Proof.mul_coord, Proof.coord_apply] at this

theorem oblique_mul_proj (F : Matrix (Fin r) (Fin n) 𝕂) (hF : F * Fᴴ = 1) (c : Fin r ↪o Fin n) :
    oblique F c * (Fᴴ * F) = oblique F c := by
  rw [oblique, Matrix.mul_assoc, ← Matrix.mul_assoc F, hF, Matrix.one_mul]

theorem proj_mul_oblique (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) (h : (F.submatrix id c).det ≠ 0) :
    (Fᴴ * F) * oblique F c = Fᴴ * F := by
  rw [Matrix.mul_assoc, Proof.mul_oblique F c h]

/-- Any injective list of columns has the squared determinant of a column set. -/
theorem exists_minor_eq (F : Matrix (Fin r) (Fin n) 𝕂) (g : Fin r → Fin n) (hg : Function.Injective g) :
    ∃ d : Fin r ↪o Fin n, ‖(F.submatrix id g).det‖ ^ 2 = minor F d := by
  obtain ⟨⟨s, p⟩, hsp⟩ := RectangularCB.enumerate_surjective (⟨g, hg⟩ : Fin r ↪ Fin n)
  refine ⟨RectangularCB.cols s, ?_⟩
  have : F.submatrix id g = (F.submatrix id (RectangularCB.cols s)).submatrix id p := by
    ext a b
    have := DFunLike.congr_fun hsp b
    exact congrArg (F a) this.symm
  rw [this, Matrix.det_permute', norm_mul, minor]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]

/-- Exchange: at a tie, no entry of `Π_c` in a column outside `c` is less than one in modulus. -/
theorem one_le_norm_oblique (F : Matrix (Fin r) (Fin n) 𝕂) (hp : 0 < least F) (c : Fin r ↪o Fin n)
    (hc : minor F c = least F) {i j : Fin n} (hi : i ∈ Set.range c) (hj : j ∉ Set.range c) :
    1 ≤ ‖oblique F c i j‖ := by
  obtain ⟨k, rfl⟩ := hi
  have hdet := Proof.det_ne_zero F hp c
  set A := F.submatrix id c with hA
  have hg : Function.Injective (Function.update (c : Fin r → Fin n) k j) := by
    intro a b hab
    by_cases ha : a = k <;> by_cases hb : b = k
    · rw [ha, hb]
    · subst ha
      rw [Function.update_self, Function.update_of_ne hb] at hab
      exact absurd ⟨b, hab.symm⟩ hj
    · subst hb
      rw [Function.update_self, Function.update_of_ne ha] at hab
      exact absurd ⟨a, hab⟩ hj
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact c.injective hab
  obtain ⟨d, hd⟩ := exists_minor_eq F _ hg
  have hsub : F.submatrix id (Function.update (c : Fin r → Fin n) k j) = A.updateCol k (fun a => F a j) := by
    ext a b
    by_cases hb : b = k
    · subst hb; simp
    · simp [Matrix.updateCol_ne hb, Function.update_of_ne hb, hA]
  have hcr : (A.updateCol k (fun a => F a j)).det = A.det * oblique F c (c k) j := by
    rw [oblique_apply_mem, ← Matrix.cramer_apply, ← Matrix.det_smul_inv_mulVec_eq_cramer _ _ (isUnit_iff_ne_zero.2 hdet)]
    rfl
  rw [hsub, hcr, norm_mul, mul_pow] at hd
  have h1 : least F ≤ minor F d := Proof.least_le F d
  have h2 : ‖A.det‖ ^ 2 = least F := hc
  rw [← hd, h2] at h1
  have h3 : 1 ≤ ‖oblique F c (c k) j‖ ^ 2 := by
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_left hcon hp
    linarith
  by_contra hcon
  push Not at hcon
  have := mul_self_lt_mul_self (norm_nonneg _) hcon
  nlinarith

/-! ### Hermitian projections: equality in Cauchy–Schwarz -/

/-- If an off-diagonal entry of a Hermitian projection is at least both diagonal entries, the two columns
are proportional. -/
theorem col_proportional (P : Matrix (Fin n) (Fin n) 𝕂) (hH : Pᴴ = P) (hP : P * P = P) {i j : Fin n} {x y : ℝ}
    (hx : P i i = (x : 𝕂)) (hy : P j j = (y : 𝕂)) (hy0 : 0 < y) (h1 : x ≤ ‖P j i‖) (h2 : y ≤ ‖P j i‖) :
    ∃ t : 𝕂, ∀ k, P k i = t * P k j := by
  have hstar : ∀ a b, star (P a b) = P b a := fun a b => by
    conv_rhs => rw [← hH]
    rfl
  have hsum : ∀ a b, ∑ k, star (P k a) * P k b = P a b := fun a b => by
    conv_rhs => rw [← hP, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hstar]
  have hy' : (y : 𝕂) ≠ 0 := RCLike.ofReal_ne_zero.2 hy0.ne'
  set z := P j i with hz
  have hij : P i j = star z := (hstar j i).symm
  refine ⟨z / y, fun k => ?_⟩
  have key : ∑ k, star (P k i - z / y * P k j) * (P k i - z / y * P k j) = ((x - ‖z‖ ^ 2 / y : ℝ) : 𝕂) := by
    have e : ∀ k, star (P k i - z / y * P k j) * (P k i - z / y * P k j) =
        star (P k i) * P k i - z / y * (star (P k i) * P k j) - star z / y * (star (P k j) * P k i)
          + star z / y * (z / y) * (star (P k j) * P k j) := by
      intro k
      have : star ((y : ℝ) : 𝕂) = (y : 𝕂) := RCLike.conj_ofReal y
      rw [star_sub, star_mul', star_div₀, this]
      ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    rw [hx, hy, hij, ← hz]
    have hn : star z * z = ((‖z‖ ^ 2 : ℝ) : 𝕂) := by
      rw [RCLike.star_def, RCLike.conj_mul]; push_cast; rfl
    have : star z / (y : 𝕂) * (z / y) * y = star z * z / y := by field_simp
    rw [this, show z / (y : 𝕂) * star z = star z * z / y by ring, show star z / (y : 𝕂) * z = star z * z / y by ring, hn]
    push_cast
    ring
  have key' : ∑ k, ‖P k i - z / y * P k j‖ ^ 2 = x - ‖z‖ ^ 2 / y := by
    apply RCLike.ofReal_injective (K := 𝕂)
    rw [← key, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RCLike.star_def, RCLike.conj_mul]
    push_cast
    rfl
  have hle : x - ‖z‖ ^ 2 / y ≤ 0 := by
    have : x ≤ ‖z‖ ^ 2 / y := by
      rw [le_div_iff₀ hy0]
      nlinarith [norm_nonneg z]
    linarith
  have hz0 : ∑ k, ‖P k i - z / y * P k j‖ ^ 2 = 0 :=
    le_antisymm (key' ▸ hle) (Finset.sum_nonneg fun _ _ => by positivity)
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 hz0 k (Finset.mem_univ k)
  have : ‖P k i - z / y * P k j‖ = 0 := by simpa using this
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

theorem proj_herm (F : Matrix (Fin r) (Fin n) 𝕂) : (Fᴴ * F)ᴴ = Fᴴ * F := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem proj_idem (F : Matrix (Fin r) (Fin n) 𝕂) (hF : F * Fᴴ = 1) : Fᴴ * F * (Fᴴ * F) = Fᴴ * F := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc F, hF, Matrix.one_mul]

/-- Two columns inside an invertible column set are not proportional. -/
theorem not_proportional (F : Matrix (Fin r) (Fin n) 𝕂) (hF : F * Fᴴ = 1) (hp : 0 < least F) (hr : 1 < r)
    (hrn : r ≤ n) {i j : Fin n} (hij : i ≠ j) (t : 𝕂) (h : ∀ k, (Fᴴ * F) k i = t * (Fᴴ * F) k j) : False := by
  classical
  obtain ⟨c, hc, -⟩ := exists_between (r := r) (Finset.subset_univ ({i, j} : Finset (Fin n)))
    (by rw [Finset.card_pair hij]; omega) (by simpa using hrn)
  have hdet := Proof.det_ne_zero F hp c
  have hP := oblique_mul_proj F hF c
  have e : ∀ b, oblique F c i b = ∑ k, oblique F c i k * (Fᴴ * F) k b := fun b => by
    conv_lhs => rw [← hP, Matrix.mul_apply]
  have h1 : oblique F c i i = t * oblique F c i j := by
    rw [e i, e j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [h]; ring
  rw [oblique_apply_col F c hdet (hc i (by simp)), oblique_apply_col F c hdet (hc j (by simp)), if_pos rfl,
    if_neg hij, mul_zero] at h1
  exact one_ne_zero h1

/-- The same for the complementary projection and two columns outside an invertible column set. -/
theorem not_proportional_compl (F : Matrix (Fin r) (Fin n) 𝕂) (hp : 0 < least F)
    (hrn : r + 1 < n) {i j : Fin n} (hij : i ≠ j) (t : 𝕂)
    (h : ∀ k, (1 - Fᴴ * F : Matrix (Fin n) (Fin n) 𝕂) k i = t * (1 - Fᴴ * F : Matrix (Fin n) (Fin n) 𝕂) k j) : False := by
  classical
  obtain ⟨c, -, hc⟩ := exists_between (r := r) (Finset.empty_subset (Finset.univ \ {i, j} : Finset (Fin n)))
    (by simp) (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hij, Finset.card_univ, Fintype.card_fin]
      omega)
  have hi : i ∉ Set.range c := fun hh => by simpa using hc i hh
  have hj : j ∉ Set.range c := fun hh => by simpa using hc j hh
  have hdet := Proof.det_ne_zero F hp c
  have hN : (1 - oblique F c)ᴴ * (1 - Fᴴ * F) = (1 - oblique F c)ᴴ := by
    have : (1 - oblique F c)ᴴ * (Fᴴ * F) = 0 := by
      rw [← proj_herm F, ← Matrix.conjTranspose_mul, Matrix.mul_sub, proj_mul_oblique F c hdet, Matrix.mul_one,
        sub_self, Matrix.conjTranspose_zero]
    rw [Matrix.mul_sub, Matrix.mul_one, this, sub_zero]
  have e : ∀ b, (1 - oblique F c)ᴴ i b = ∑ k, (1 - oblique F c)ᴴ i k * (1 - Fᴴ * F : Matrix (Fin n) (Fin n) 𝕂) k b := fun b => by
    conv_lhs => rw [← hN, Matrix.mul_apply]
  have h1 : (1 - oblique F c)ᴴ i i = t * (1 - oblique F c)ᴴ i j := by
    rw [e i, e j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [h]; ring
  rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.sub_apply,
    Proof.oblique_apply_of_notMem F c hi, Proof.oblique_apply_of_notMem F c hj, Matrix.one_apply_eq,
    Matrix.one_apply_ne hij.symm] at h1
  simp at h1

/-! ### Z1: leaves -/

theorem average_apply (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (i j : Fin n) :
    average F w i j = ∑ c, (w c : 𝕂) * oblique F c i j := by
  rw [average, Matrix.sum_apply]; rfl

theorem covered (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hF : F ∈ parseval 𝕂 r n)
    (hr : 1 ≤ r) (hp : 0 < least F) (hb : Balanced F w) (i : Fin n) : ∃ c ∈ support w, i ∈ Set.range c := by
  by_contra hcon
  push Not at hcon
  have hrow : ∀ j, (Fᴴ * F) i j = 0 := fun j => by
    rw [← hb.2, average_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : w c = 0
    · simp [hc]
    · rw [Proof.oblique_apply_of_notMem F c (hcon c hc), mul_zero]
  have hcol : ∀ k, (Fᴴ * F) k i = 0 := fun k => by
    rw [← proj_herm F, Matrix.conjTranspose_apply, hrow, star_zero]
  obtain ⟨c0, -⟩ := exists_emb_of_tieWeight hb.1
  obtain ⟨c, hc, -⟩ := exists_between (r := r) (Finset.subset_univ ({i} : Finset (Fin n))) (by simpa using hr)
    (by simpa using le_of_emb c0)
  have h1 := oblique_apply_col F c (Proof.det_ne_zero F hp c) (hc i (by simp)) i
  rw [← oblique_mul_proj F hF c, Matrix.mul_apply, if_pos rfl] at h1
  simp [hcol] at h1

theorem leaf_row (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hb : Balanced F w) {i : Fin n}
    {c : Fin r ↪o Fin n} (hi : IsLeaf w i c) (j : Fin n) : (Fᴴ * F) i j = (w c : 𝕂) * oblique F c i j := by
  rw [← hb.2, average_apply]
  refine Finset.sum_eq_single c (fun d _ hd => ?_) fun h => absurd (Finset.mem_univ c) h
  by_cases hw : w d = 0
  · simp [hw]
  · rw [Proof.oblique_apply_of_notMem F d fun h => hd (hi.2.2 d hw h), mul_zero]

theorem leaves_on_one_set (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hF : F ∈ parseval 𝕂 r n)
    (hr : 1 < r) (hp : 0 < least F) (hb : Balanced F w) {i j : Fin n} {c d : Fin r ↪o Fin n}
    (hi : IsLeaf w i c) (hj : IsLeaf w j d) : c = d := by
  by_contra hcd
  have hjc : j ∉ Set.range c := fun h => hcd (hj.2.2 c hi.1 h)
  have hid : i ∉ Set.range d := fun h => hcd (hi.2.2 d hj.1 h).symm
  have hij : i ≠ j := fun h => hjc (h ▸ hi.2.1)
  have key : ∀ {a b : Fin n} {e : Fin r ↪o Fin n}, IsLeaf w a e → b ∉ Set.range e →
      0 < w e ∧ (Fᴴ * F) a a = (w e : 𝕂) ∧ w e ≤ ‖(Fᴴ * F) a b‖ := by
    intro a b e ha hbe
    have hpos : 0 < w e := lt_of_le_of_ne (hb.1.1 e) (Ne.symm ha.1)
    refine ⟨hpos, ?_, ?_⟩
    · rw [leaf_row F w hb ha, oblique_apply_col F e (Proof.det_ne_zero F hp e) ha.2.1, if_pos rfl, mul_one]
    · rw [leaf_row F w hb ha, norm_mul, RCLike.norm_ofReal, abs_of_pos hpos]
      exact le_mul_of_one_le_right hpos.le (one_le_norm_oblique F hp e (hb.1.2.2 e ha.1) ha.2.1 hbe)
  obtain ⟨-, hii, hic⟩ := key hi hjc
  obtain ⟨hd0, hjj, hjd⟩ := key hj hid
  have hs : ‖(Fᴴ * F) i j‖ = ‖(Fᴴ * F) j i‖ := by
    conv_lhs => rw [← proj_herm F, Matrix.conjTranspose_apply, norm_star]
  obtain ⟨t, ht⟩ := col_proportional _ (proj_herm F) (proj_idem F hF) hii hjj hd0 (hs ▸ hic) hjd
  exact not_proportional F hF hp hr (le_of_emb c) hij t ht

/-- Double count: every point is on a set, and all points of degree one are on one and the same set. -/
theorem count_bound {α : Type*} (S : Finset α) (R : Fin n → α → Prop) (q : ℕ)
    [∀ i, DecidablePred (R i)] (hq : ∀ c ∈ S, (Finset.univ.filter fun i => R i c).card = q)
    (hcov : ∀ i, ∃ c ∈ S, R i c)
    (hleaf : ∀ i j c d, (c ∈ S ∧ R i c ∧ ∀ e ∈ S, R i e → e = c) → (d ∈ S ∧ R j d ∧ ∀ e ∈ S, R j e → e = d) → c = d) :
    2 * n ≤ q * (S.card + 1) := by
  classical
  let deg (i : Fin n) := (S.filter (R i)).card
  have hsum : ∑ i, deg i = q * S.card := by
    have : ∑ i, deg i = ∑ c ∈ S, (Finset.univ.filter fun i => R i c).card := by
      simp only [deg, Finset.card_filter]
      exact Finset.sum_comm
    rw [this, Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, mul_comm]
  let L := Finset.univ.filter fun i => deg i = 1
  have hL : L.card ≤ q := by
    have hleafOf : ∀ i ∈ L, ∃ c, c ∈ S ∧ R i c ∧ ∀ e ∈ S, R i e → e = c := by
      intro i hi
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hi).2
      have hmem : ∀ e, e ∈ S ∧ R i e ↔ e = c := fun e => by
        rw [← Finset.mem_filter, hc, Finset.mem_singleton]
      exact ⟨c, ((hmem c).2 rfl).1, ((hmem c).2 rfl).2, fun e he h => (hmem e).1 ⟨he, h⟩⟩
    rcases L.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · simp [h]
    · obtain ⟨c, hc⟩ := hleafOf i hi
      rw [← hq c hc.1]
      refine Finset.card_le_card fun j hj => ?_
      obtain ⟨d, hd⟩ := hleafOf j hj
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hleaf i j c d hc hd ▸ hd.2.1⟩
  have h2 : ∑ _i : Fin n, 2 ≤ ∑ i, (deg i + if deg i = 1 then 1 else 0) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have : 0 < deg i := by
      obtain ⟨c, hc, h⟩ := hcov i
      exact Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨hc, h⟩⟩
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, hsum, ← Finset.card_filter] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have : (Finset.univ.filter fun i => deg i = 1).card ≤ q := hL
  rw [mul_add, mul_one]
  omega

theorem ncard_support (w : (Fin r ↪o Fin n) → ℝ) [DecidablePred fun c => w c ≠ 0] :
    (support w).ncard = (Finset.univ.filter fun c => w c ≠ 0).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext c
  simp [support]

theorem free_bound (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hF : F ∈ parseval 𝕂 r n)
    (hr : 1 < r) (hp : 0 < least F) (hb : Balanced F w) : 2 * n ≤ r * ((support w).ncard + 1) := by
  classical
  rw [ncard_support]
  refine count_bound _ (fun i (c : Fin r ↪o Fin n) => i ∈ Set.range c) r (fun c _ => card_range c) ?_ ?_
  · intro i
    obtain ⟨c, hc, h⟩ := covered F w hF hr.le hp hb i
    exact ⟨c, by simpa [support] using hc, h⟩
  · intro i j c d hc hd
    refine leaves_on_one_set F w hF hr hp hb (i := i) (j := j) ⟨?_, hc.2.1, ?_⟩ ⟨?_, hd.2.1, ?_⟩
    · simpa [support] using hc.1
    · exact fun e he h => hc.2.2 e (by simpa [support] using he) h
    · simpa [support] using hd.1
    · exact fun e he h => hd.2.2 e (by simpa [support] using he) h

/-! ### Z1, complementary bound: columns missed by a weighted set -/

theorem compl_apply (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hb : Balanced F w) (i j : Fin n) :
    (1 - Fᴴ * F : Matrix (Fin n) (Fin n) 𝕂) i j = ∑ c, (w c : 𝕂) * (1 - oblique F c : Matrix (Fin n) (Fin n) 𝕂) i j := by
  have h1 : ∑ c, (w c : 𝕂) = 1 := by rw [← RCLike.ofReal_sum, hb.1.2.1, RCLike.ofReal_one]
  simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
  rw [← hb.2, average_apply]

theorem compl_col (F : Matrix (Fin r) (Fin n) 𝕂) (hp : 0 < least F) (c : Fin r ↪o Fin n) {i : Fin n}
    (hi : i ∈ Set.range c) (j : Fin n) : (1 - oblique F c : Matrix (Fin n) (Fin n) 𝕂) j i = 0 := by
  rw [Matrix.sub_apply, oblique_apply_col F c (Proof.det_ne_zero F hp c) hi, Matrix.one_apply, sub_self]

theorem compl_herm (F : Matrix (Fin r) (Fin n) 𝕂) : (1 - Fᴴ * F)ᴴ = 1 - Fᴴ * F := by
  rw [Matrix.conjTranspose_sub, proj_herm, Matrix.conjTranspose_one]

theorem compl_idem (F : Matrix (Fin r) (Fin n) 𝕂) (hF : F * Fᴴ = 1) :
    (1 - Fᴴ * F) * (1 - Fᴴ * F) = 1 - Fᴴ * F := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, proj_idem F hF]
  simp

theorem missed (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (_hF : F ∈ parseval 𝕂 r n)
    (hrn : r + 1 < n) (hp : 0 < least F) (hb : Balanced F w) (i : Fin n) : ∃ c ∈ support w, i ∉ Set.range c := by
  classical
  by_contra hcon
  push Not at hcon
  have hcol : ∀ k, (1 - Fᴴ * F : Matrix (Fin n) (Fin n) 𝕂) k i = 0 := fun k => by
    rw [compl_apply F w hb]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : w c = 0
    · simp [hc]
    · rw [compl_col F hp c (hcon c hc), mul_zero]
  obtain ⟨j, hj⟩ : ∃ j : Fin n, i ≠ j := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, hj.symm⟩
  exact not_proportional_compl F hp hrn hj 0 fun k => by rw [hcol, zero_mul]

theorem coleaf_col (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hp : 0 < least F)
    (hb : Balanced F w) {i : Fin n} {c : Fin r ↪o Fin n}
    (hi : ∀ d, w d ≠ 0 → i ∉ Set.range d → d = c) (j : Fin n) :
    (1 - Fᴴ * F : Matrix (Fin n) (Fin n) 𝕂) j i = (w c : 𝕂) * (1 - oblique F c : Matrix (Fin n) (Fin n) 𝕂) j i := by
  rw [compl_apply F w hb]
  refine Finset.sum_eq_single c (fun d _ hd => ?_) fun h => absurd (Finset.mem_univ c) h
  by_cases hw : w d = 0
  · simp [hw]
  · rw [compl_col F hp d (by by_contra h; exact hd (hi d hw h)), mul_zero]

theorem coleaves_on_one_set (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hF : F ∈ parseval 𝕂 r n)
    (hrn : r + 1 < n) (hp : 0 < least F) (hb : Balanced F w) {i j : Fin n} {c d : Fin r ↪o Fin n}
    (hc : w c ≠ 0) (hic : i ∉ Set.range c) (hi : ∀ e, w e ≠ 0 → i ∉ Set.range e → e = c)
    (hd : w d ≠ 0) (hjd : j ∉ Set.range d) (hj : ∀ e, w e ≠ 0 → j ∉ Set.range e → e = d) : c = d := by
  by_contra hcd
  have hjc : j ∈ Set.range c := by by_contra h; exact hcd (hj c hc h)
  have hid : i ∈ Set.range d := by by_contra h; exact hcd (hi d hd h).symm
  have hij : i ≠ j := fun h => hic (h ▸ hjc)
  have key : ∀ {a b : Fin n} {e : Fin r ↪o Fin n}, w e ≠ 0 → a ∉ Set.range e →
      (∀ g, w g ≠ 0 → a ∉ Set.range g → g = e) → b ∈ Set.range e →
      0 < w e ∧ (1 - Fᴴ * F : Matrix (Fin n) (Fin n) 𝕂) a a = (w e : 𝕂) ∧ w e ≤ ‖(1 - Fᴴ * F : Matrix (Fin n) (Fin n) 𝕂) b a‖ := by
    intro a b e he hae ha hbe
    have hpos : 0 < w e := lt_of_le_of_ne (hb.1.1 e) (Ne.symm he)
    have hab : b ≠ a := fun h => hae (h ▸ hbe)
    refine ⟨hpos, ?_, ?_⟩
    · rw [coleaf_col F w hp hb ha, Matrix.sub_apply, Proof.oblique_apply_of_notMem F e hae, Matrix.one_apply_eq,
        sub_zero, mul_one]
    · rw [coleaf_col F w hp hb ha, norm_mul, RCLike.norm_ofReal, abs_of_pos hpos, Matrix.sub_apply,
        Matrix.one_apply_ne hab, zero_sub, norm_neg]
      exact le_mul_of_one_le_right hpos.le (one_le_norm_oblique F hp e (hb.1.2.2 e he) hbe hae)
  obtain ⟨-, hii, h1⟩ := key hc hic hi hjc
  obtain ⟨hd0, hjj, h2⟩ := key hd hjd hj hid
  have hs : ‖(1 - Fᴴ * F : Matrix (Fin n) (Fin n) 𝕂) i j‖ = ‖(1 - Fᴴ * F : Matrix (Fin n) (Fin n) 𝕂) j i‖ := by
    conv_lhs => rw [← compl_herm F, Matrix.conjTranspose_apply, norm_star]
  obtain ⟨t, ht⟩ := col_proportional _ (compl_herm F) (compl_idem F hF) hii hjj hd0 h1 (hs ▸ h2)
  exact not_proportional_compl F hp hrn hij t ht

theorem free_bound_compl (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hF : F ∈ parseval 𝕂 r n)
    (_hr : 1 ≤ r) (hrn : r + 1 < n) (hp : 0 < least F) (hb : Balanced F w) :
    2 * n ≤ (n - r) * ((support w).ncard + 1) := by
  classical
  rw [ncard_support]
  refine count_bound _ (fun i (c : Fin r ↪o Fin n) => i ∉ Set.range c) (n - r)
    (fun c _ => card_range_compl c) ?_ ?_
  · intro i
    obtain ⟨c, hc, h⟩ := missed F w hF hrn hp hb i
    exact ⟨c, by simpa [support] using hc, h⟩
  · intro i j c d hc hd
    refine coleaves_on_one_set F w hF hrn hp hb (i := i) (j := j) (by simpa using hc.1) hc.2.1 ?_
      (by simpa using hd.1) hd.2.1 ?_
    · exact fun e he h => hc.2.2 e (by simpa using he) h
    · exact fun e he h => hd.2.2 e (by simpa using he) h

end Leaf

section TwoRows
/-! ### Z2, step 1: first-order form of the balance law -/

section General
variable {𝕂 : Type*} [RCLike 𝕂] {r n : ℕ}

/-- Moving `F` in the direction `X`: the trace on the whole frame is the weighted trace over the ties. -/
theorem trace_balance (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hF : F * Fᴴ = 1)
    (hb : Balanced F w) (X : Matrix (Fin r) (Fin n) 𝕂) :
    (Fᴴ * X).trace = ∑ c, (w c : 𝕂) * ((F.submatrix id c)⁻¹ * X.submatrix id c).trace := by
  have h1 : Fᴴ = average F w * Fᴴ := by
    rw [hb.2, Matrix.mul_assoc, hF, Matrix.mul_one]
  have h2 : ∀ c, oblique F c * Fᴴ = (1 : Matrix (Fin n) (Fin n) 𝕂).submatrix id c * (F.submatrix id c)⁻¹ := fun c => by
    rw [oblique, Matrix.mul_assoc, hF, Matrix.mul_one]
  conv_lhs => rw [h1, average, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, h2, smul_eq_mul, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc, Proof.mul_coord]

end General

/-! ### Z2, step 2: tangent inequalities -/

open Real

/-- `sin` lies strictly below its tangents on `(0, π)`. -/
theorem sin_lt_tangent {x y : ℝ} (hx0 : 0 < x) (hx : x < π) (hy0 : 0 < y) (hy : y < π) (hxy : y ≠ x) :
    sin y < sin x + cos x * (y - x) := by
  have hx' : x ∈ Set.Icc 0 π := ⟨hx0.le, hx.le⟩
  have hy' : y ∈ Set.Icc 0 π := ⟨hy0.le, hy.le⟩
  rcases lt_or_gt_of_ne hxy with h | h
  · have := strictConcaveOn_sin_Icc.lt_slope_of_hasDerivAt hy' hx' h (hasDerivAt_sin x)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · have := strictConcaveOn_sin_Icc.slope_lt_of_hasDerivAt hx' hy' h (hasDerivAt_sin x)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.2 h)] at this
    linarith

/-- `log sin` lies strictly below its tangents on `(0, π)`. -/
theorem log_sin_lt {x y : ℝ} (hx0 : 0 < x) (hx : x < π) (hy0 : 0 < y) (hy : y < π) (hxy : y ≠ x) :
    log (sin y) < log (sin x) + cos x / sin x * (y - x) := by
  have hsx := sin_pos_of_pos_of_lt_pi hx0 hx
  have hsy := sin_pos_of_pos_of_lt_pi hy0 hy
  have h1 := log_le_sub_one_of_pos (div_pos hsy hsx)
  rw [log_div hsy.ne' hsx.ne'] at h1
  have h2 : sin y / sin x - 1 < cos x / sin x * (y - x) := by
    rw [div_sub_one hsx.ne', div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right (by linarith [sin_lt_tangent hx0 hx hy0 hy hxy]) hsx
  linarith

theorem log_sin_le {x y : ℝ} (hx0 : 0 < x) (hx : x < π) (hy0 : 0 < y) (hy : y < π) :
    log (sin y) ≤ log (sin x) + cos x / sin x * (y - x) := by
  by_cases h : y = x
  · simp [h]
  · exact (log_sin_lt hx0 hx hy0 hy h).le

/-- `log` lies strictly below its tangents. -/
theorem log_lt_tangent {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (h : x ≠ a) : log x < log a + (x - a) / a := by
  have h1 : log (x / a) < x / a - 1 := log_lt_sub_one_of_pos (div_pos hx ha) fun e => h ((div_eq_one_iff_eq ha.ne').1 e)
  rw [log_div hx.ne' ha.ne', div_sub_one ha.ne'] at h1
  linarith

theorem log_le_tangent {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : log x ≤ log a + (x - a) / a := by
  by_cases h : x = a
  · simp [h]
  · exact (log_lt_tangent ha hx h).le

/-! ### Z2, step 3: the sines of the regular frame -/

theorem sin_mul_sub (n d : ℝ) (hn : 0 < n) :
    sin (π * d / n) - sin (π / n) = 2 * sin (π * (d - 1) / (2 * n)) * cos (π * (d + 1) / (2 * n)) := by
  rw [sin_sub_sin]
  congr 2
  · congr 1; field_simp
  · field_simp

theorem sin_ge {n d : ℝ} (hd : 1 ≤ d) (hdn : d + 1 ≤ n) : sin (π / n) ≤ sin (π * d / n) := by
  have hn : 0 < n := by linarith
  have h := sin_mul_sub n d hn
  have h1 : 0 ≤ sin (π * (d - 1) / (2 * n)) := by
    apply sin_nonneg_of_nonneg_of_le_pi
    · have := mul_nonneg pi_pos.le (sub_nonneg.2 hd); positivity
    · rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
  have h2 : 0 ≤ cos (π * (d + 1) / (2 * n)) := by
    apply cos_nonneg_of_neg_pi_div_two_le_of_le
    · have : 0 ≤ π * (d + 1) / (2 * n) := by have := pi_pos; positivity
      linarith [pi_pos]
    · rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
  have := mul_nonneg h1 h2
  linarith

theorem sin_gt {n d : ℝ} (hd : 1 < d) (hdn : d + 1 < n) : sin (π / n) < sin (π * d / n) := by
  have hn : 0 < n := by linarith
  have h := sin_mul_sub n d hn
  have h1 : 0 < sin (π * (d - 1) / (2 * n)) := by
    apply sin_pos_of_pos_of_lt_pi
    · have := mul_pos pi_pos (sub_pos.2 hd); positivity
    · rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have h2 : 0 < cos (π * (d + 1) / (2 * n)) := by
    apply cos_pos_of_mem_Ioo
    constructor
    · have : 0 ≤ π * (d + 1) / (2 * n) := by have := pi_pos; positivity
      linarith [pi_pos]
    · rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have := mul_pos h1 h2
  linarith

/-! ### Z2, step 4: polar form of a real frame with two rows -/

theorem exists_polar (x y : ℝ) : ∃ ρ θ : ℝ, 0 ≤ θ ∧ θ < π ∧ x = ρ * cos θ ∧ y = ρ * sin θ := by
  set z : ℂ := ⟨x, y⟩ with hz
  have hx : x = ‖z‖ * cos z.arg := (Complex.norm_mul_cos_arg z).symm
  have hy : y = ‖z‖ * sin z.arg := (Complex.norm_mul_sin_arg z).symm
  rcases lt_or_ge z.arg 0 with h | h
  · refine ⟨-‖z‖, z.arg + π, by linarith [Complex.neg_pi_lt_arg z], by linarith, ?_, ?_⟩
    · rw [cos_add_pi]; linarith
    · rw [sin_add_pi]; linarith
  · rcases (Complex.arg_le_pi z).lt_or_eq with h' | h'
    · exact ⟨‖z‖, z.arg, h, h', hx, hy⟩
    · refine ⟨-‖z‖, 0, le_rfl, pi_pos, ?_, ?_⟩
      · rw [h', cos_pi] at hx; rw [cos_zero]; linarith
      · rw [h', sin_pi] at hy; rw [sin_zero]; linarith

variable {n : ℕ}

/-- `F` has columns `ρ_i (cos θ_i, sin θ_i)` with angles in `[0, π)`. -/
structure Polar (F : Matrix (Fin 2) (Fin n) ℝ) (ρ θ : Fin n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ θ i
  lt_pi : ∀ i, θ i < π
  fst : ∀ i, F 0 i = ρ i * cos (θ i)
  snd : ∀ i, F 1 i = ρ i * sin (θ i)

theorem exists_polar_frame (F : Matrix (Fin 2) (Fin n) ℝ) : ∃ ρ θ, Polar F ρ θ := by
  choose ρ θ h using fun i => exists_polar (F 0 i) (F 1 i)
  exact ⟨ρ, θ, fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2.1, fun i => (h i).2.2.2⟩

variable {F : Matrix (Fin 2) (Fin n) ℝ} {ρ θ : Fin n → ℝ}

theorem Polar.det (h : Polar F ρ θ) (c : Fin 2 ↪o Fin n) :
    (F.submatrix id c).det = ρ (c 0) * ρ (c 1) * sin (θ (c 1) - θ (c 0)) := by
  rw [Matrix.det_fin_two, sin_sub]
  simp only [Matrix.submatrix_apply, id_eq, h.fst, h.snd]
  ring

theorem Polar.minor (h : Polar F ρ θ) (c : Fin 2 ↪o Fin n) :
    minor F c = ρ (c 0) ^ 2 * ρ (c 1) ^ 2 * sin (θ (c 1) - θ (c 0)) ^ 2 := by
  rw [BalanceLaw.minor, h.det, Real.norm_eq_abs, sq_abs]
  ring

/-- The two-column set `{i, j}`. -/
theorem exists_pair {i j : Fin n} (hij : i < j) : ∃ c : Fin 2 ↪o Fin n, c 0 = i ∧ c 1 = j :=
  ⟨OrderEmbedding.ofStrictMono ![i, j] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simpa using hij), rfl, rfl⟩

theorem Polar.le_pair (h : Polar F ρ θ) {i j : Fin n} (hij : i ≠ j) :
    least F ≤ ρ i ^ 2 * ρ j ^ 2 * sin (θ j - θ i) ^ 2 := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · obtain ⟨c, h0, h1⟩ := exists_pair hlt
    have := Proof.least_le F c
    rwa [h.minor, h0, h1] at this
  · obtain ⟨c, h0, h1⟩ := exists_pair hlt
    have := Proof.least_le F c
    rw [h.minor, h0, h1, ← neg_sub, sin_neg, neg_sq] at this
    linarith

theorem Polar.rho_ne (h : Polar F ρ θ) (hn : 2 ≤ n) (hp : 0 < least F) (i : Fin n) : ρ i ≠ 0 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j, hj⟩ := exists_ne i
  intro h0
  have := hp.trans_le (h.le_pair hj.symm)
  simp [h0] at this

theorem Polar.injective (h : Polar F ρ θ) (hp : 0 < least F) : Function.Injective θ := by
  intro i j hij
  by_contra hne
  have := hp.trans_le (h.le_pair hne)
  simp [hij] at this

theorem Polar.sum_sq (h : Polar F ρ θ) (hF : F * Fᴴ = 1) : ∑ i, ρ i ^ 2 = 2 := by
  have := congrArg Matrix.trace hF
  rw [Matrix.trace_one, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib] at this
  simp only [Matrix.conjTranspose_apply, star_trivial, h.fst, h.snd, Fintype.card_fin] at this
  push_cast at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => by linear_combination (-(ρ i ^ 2)) * sin_sq_add_cos_sq (θ i)

/-! ### Z2, step 5: the balance law for rescaling and turning the columns -/

theorem trace_inv_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A⁻¹ * B).trace = (A 1 1 * B 0 0 - A 0 1 * B 1 0 - A 1 0 * B 0 1 + A 0 0 * B 1 1) / A.det := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv', Matrix.trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem Polar.balance (h : Polar F ρ θ) (hF : F * Fᴴ = 1) (hp : 0 < least F) {w : (Fin 2 ↪o Fin n) → ℝ}
    (hb : Balanced F w) (a φ : Fin n → ℝ) :
    ∑ i, a i * ρ i ^ 2 = ∑ c, w c * (a (c 0) + a (c 1) +
      cos (θ (c 1) - θ (c 0)) / sin (θ (c 1) - θ (c 0)) * (φ (c 1) - φ (c 0))) := by
  let X : Matrix (Fin 2) (Fin n) ℝ :=
    Matrix.of ![fun i => a i * F 0 i - φ i * F 1 i, fun i => a i * F 1 i + φ i * F 0 i]
  have hX0 : ∀ i, X 0 i = a i * F 0 i - φ i * F 1 i := fun _ => rfl
  have hX1 : ∀ i, X 1 i = a i * F 1 i + φ i * F 0 i := fun _ => rfl
  have key := trace_balance F w hF hb X
  have hL : (Fᴴ * X).trace = ∑ i, a i * ρ i ^ 2 := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, hX0, hX1]
    simp only [Matrix.conjTranspose_apply, star_trivial, h.fst, h.snd]
    linear_combination (a i * ρ i ^ 2) * sin_sq_add_cos_sq (θ i)
  rw [← hL, key]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hdet := Proof.det_ne_zero F hp c
  rw [trace_inv_mul, h.det]
  rw [h.det] at hdet
  have hs : sin (θ (c 1) - θ (c 0)) ≠ 0 := right_ne_zero_of_mul hdet
  have hr0 : ρ (c 0) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hdet)
  have hr1 : ρ (c 1) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hdet)
  have hw : ((w c : ℝ) : ℝ) = w c := rfl
  simp only [Matrix.submatrix_apply, id_eq, hX0, hX1, h.fst, h.snd, RCLike.ofReal_real_eq_id]
  congr 1
  have e : cos (θ (c 1) - θ (c 0)) / sin (θ (c 1) - θ (c 0)) * (φ (c 1) - φ (c 0)) =
      (ρ (c 0) * ρ (c 1) * cos (θ (c 1) - θ (c 0)) * (φ (c 1) - φ (c 0))) /
        (ρ (c 0) * ρ (c 1) * sin (θ (c 1) - θ (c 0))) := by
    field_simp
  have e2 : a (c 0) + a (c 1) = (a (c 0) + a (c 1)) * (ρ (c 0) * ρ (c 1) * sin (θ (c 1) - θ (c 0))) /
        (ρ (c 0) * ρ (c 1) * sin (θ (c 1) - θ (c 0))) := by
    rw [mul_div_cancel_right₀ _ hdet]
  rw [e, e2, ← add_div]
  congr 1
  rw [sin_sub, cos_sub]
  ring

/-! ### Z2, step 6: a balanced frame is at least as good as the regular one -/

/-- The value of the regular frame. -/
noncomputable def regular (n : ℕ) : ℝ := 4 / (n : ℝ) ^ 2 * sin (π / n) ^ 2

theorem sin_step_pos (hn : 2 ≤ n) : 0 < sin (π / n) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply sin_pos_of_pos_of_lt_pi (div_pos pi_pos (by linarith))
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [pi_pos]

theorem log_regular (hn : 2 ≤ n) : log (regular n) = 2 * log (2 / n) + 2 * log (sin (π / n)) := by
  have hs := sin_step_pos hn
  have h0 : (0 : ℝ) < n := by have : 0 < n := by omega
                              exact_mod_cast this
  have : regular n = (2 / n) ^ 2 * sin (π / n) ^ 2 := by rw [regular]; ring
  rw [this, log_mul (by positivity) (by positivity), log_pow, log_pow]
  norm_num

theorem regular_pos (hn : 2 ≤ n) : 0 < regular n := by
  have hs := sin_step_pos hn
  have h0 : (0 : ℝ) < n := by have : 0 < n := by omega
                              exact_mod_cast this
  rw [regular]; positivity

/-- One tie: turning and rescaling toward the regular frame gains at least `log regular - log least`. -/
theorem tie_gain (hn : 2 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx : x < π) {a b : ℕ} (hab : a < b) (hb : b < n) :
    log (sin (π / n)) ≤ log (sin x) + cos x / sin x * (π * ((b : ℝ) - a) / n - x) := by
  have h0 : (0 : ℝ) < n := by have : 0 < n := by omega
                              exact_mod_cast this
  have h1 : (1 : ℝ) ≤ (b : ℝ) - a := by
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    linarith
  have h2 : (b : ℝ) - a + 1 ≤ n := by
    have : (b : ℝ) + 1 ≤ n := by exact_mod_cast hb
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  refine (log_le_log (sin_step_pos hn) (sin_ge h1 h2)).trans (log_sin_le hx0 hx ?_ ?_)
  · have := pi_pos; positivity
  · rw [div_lt_iff₀ h0]; nlinarith [pi_pos]

theorem Polar.regular_le (h : Polar F ρ θ) (hn : 2 ≤ n) (hF : F * Fᴴ = 1) (hp : 0 < least F)
    {w : (Fin 2 ↪o Fin n) → ℝ} (hb : Balanced F w) (e : Equiv.Perm (Fin n)) (he : StrictMono (θ ∘ e)) :
    regular n ≤ least F := by
  have h0 : (0 : ℝ) < n := by have : 0 < n := by omega
                              exact_mod_cast this
  have hrho := h.rho_ne hn hp
  let k : Fin n → ℝ := fun i => ((e.symm i : Fin n) : ℕ)
  have hk : ∀ {i j}, θ i < θ j → ((e.symm i : Fin n) : ℕ) < ((e.symm j : Fin n) : ℕ) := by
    intro i j hij
    have : (θ ∘ e) (e.symm i) < (θ ∘ e) (e.symm j) := by simpa using hij
    exact he.lt_iff_lt.1 this
  have key := h.balance hF hp hb (fun i => log (2 / n) - log (ρ i ^ 2)) (fun i => 2 * (π * k i / n - θ i))
  -- the left side is at most zero
  have hL : ∑ i, (log (2 / n) - log (ρ i ^ 2)) * ρ i ^ 2 ≤ 0 := by
    have : ∀ i, (log (2 / n) - log (ρ i ^ 2)) * ρ i ^ 2 ≤ 2 / n - ρ i ^ 2 := by
      intro i
      have hr : 0 < ρ i ^ 2 := by have := hrho i; positivity
      have := log_le_tangent hr (show (0 : ℝ) < 2 / n by positivity)
      rw [← le_div_iff₀ hr]
      linarith
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    rw [Finset.sum_sub_distrib, h.sum_sq hF, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ h0.ne', sub_self]
  -- every tie contributes at least `log regular - log least`
  have hR : ∀ c, w c * (log (regular n) - log (least F)) ≤ w c * ((log (2 / n) - log (ρ (c 0) ^ 2)) +
      (log (2 / n) - log (ρ (c 1) ^ 2)) + cos (θ (c 1) - θ (c 0)) / sin (θ (c 1) - θ (c 0)) *
        (2 * (π * k (c 1) / n - θ (c 1)) - 2 * (π * k (c 0) / n - θ (c 0)))) := by
    intro c
    by_cases hc : w c = 0
    · simp [hc]
    refine mul_le_mul_of_nonneg_left ?_ (hb.1.1 c)
    have hne : c 0 ≠ c 1 := fun h => absurd (c.injective h) (by decide)
    have hm := hb.1.2.2 c hc
    rw [h.minor] at hm
    have hs0 : sin (θ (c 1) - θ (c 0)) ≠ 0 := by
      intro hs
      rw [hs] at hm
      simp at hm
      exact hp.ne hm
    have h1 := hrho (c 0)
    have h2 := hrho (c 1)
    rw [log_regular hn, ← hm, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow (n := 2) (x := sin _)]
    push_cast
    have hgain : log (sin (π / n)) ≤ log (sin (θ (c 1) - θ (c 0))) + cos (θ (c 1) - θ (c 0)) / sin (θ (c 1) - θ (c 0)) *
        (π * (k (c 1) - k (c 0)) / n - (θ (c 1) - θ (c 0))) := by
      rcases lt_or_gt_of_ne ((h.injective hp).ne hne) with hlt | hlt
      · exact tie_gain hn (sub_pos.2 hlt) (by linarith [h.lt_pi (c 1), h.nonneg (c 0)]) (hk hlt) (Fin.is_lt _)
      · have := tie_gain hn (sub_pos.2 hlt) (by linarith [h.lt_pi (c 0), h.nonneg (c 1)]) (hk hlt) (Fin.is_lt _)
        rw [← neg_sub (θ (c 1)), sin_neg, cos_neg, log_neg_eq_log, div_neg] at this
        refine this.trans_eq ?_
        simp only [k]
        ring
    have : cos (θ (c 1) - θ (c 0)) / sin (θ (c 1) - θ (c 0)) *
        (2 * (π * k (c 1) / n - θ (c 1)) - 2 * (π * k (c 0) / n - θ (c 0))) =
        2 * (cos (θ (c 1) - θ (c 0)) / sin (θ (c 1) - θ (c 0)) *
        (π * (k (c 1) - k (c 0)) / n - (θ (c 1) - θ (c 0)))) := by ring
    rw [this]
    linarith
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hR c
  rw [← key, ← Finset.sum_mul, hb.1.2.1, one_mul] at hsum
  have : log (regular n) ≤ log (least F) := by linarith
  exact (log_le_log_iff (regular_pos hn) hp).1 this

/-! ### Z2, step 7: the regular value is an upper bound, with equality only for the regular frame -/

/-- The cyclic gaps between consecutive angles, the last one through `π`. -/
noncomputable def step {N : ℕ} (T : Fin (N + 1) → ℝ) (k : Fin (N + 1)) : ℝ :=
  T (k + 1) - T k + if k = Fin.last N then π else 0

theorem cyclic {N : ℕ} (hN : 1 ≤ N) {L T : Fin (N + 1) → ℝ} {m : ℝ} (hL : ∀ k, 0 < L k) (hsum : ∑ k, L k = 2)
    (hT : StrictMono T) (h0 : ∀ k, 0 ≤ T k) (hπ : ∀ k, T k < π)
    (h : ∀ j k, j ≠ k → m ≤ L j * L k * sin (T k - T j) ^ 2) (hm : regular (N + 1) ≤ m) :
    m = regular (N + 1) ∧ (∀ k, L k = 2 / ((N + 1 : ℕ) : ℝ)) ∧ ∀ k, step T k = π / ((N + 1 : ℕ) : ℝ) := by
  set M : ℝ := ((N + 1 : ℕ) : ℝ) with hM
  have hM0 : 0 < M := by rw [hM]; positivity
  have hM2 : 2 ≤ M := by rw [hM]; exact_mod_cast (by omega : 2 ≤ N + 1)
  have hreg := regular_pos (n := N + 1) (by omega)
  have hmpos : 0 < m := hreg.trans_le hm
  have hstep : ∀ k, 0 < step T k ∧ step T k < π ∧ sin (step T k) ^ 2 = sin (T (k + 1) - T k) ^ 2 := by
    intro k
    by_cases hk : k = Fin.last N
    · subst hk
      have hlt : T 0 < T (Fin.last N) := hT (Fin.lt_def.2 (by rw [Fin.val_last, Fin.val_zero]; omega))
      rw [step, if_pos rfl, Fin.last_add_one]
      refine ⟨by linarith [h0 0, hπ (Fin.last N)], by linarith, ?_⟩
      rw [sin_add_pi, neg_sq]
    · have hlt : T k < T (k + 1) := hT (Fin.lt_add_one_iff.2 (Fin.lt_last_iff_ne_last.2 hk))
      rw [step, if_neg hk, add_zero]
      exact ⟨by linarith, by linarith [h0 k, hπ (k + 1)], rfl⟩
  have hne : ∀ k : Fin (N + 1), k ≠ k + 1 := by
    intro k hk
    have := (hstep k).1
    rw [step, ← hk, sub_self, zero_add] at this
    split_ifs at this with h1
    · have h2 := hT (show (0 : Fin (N + 1)) < Fin.last N from Fin.lt_def.2 (by rw [Fin.val_last, Fin.val_zero]; omega))
      rw [h1, Fin.last_add_one] at hk
      rw [hk] at h2
      exact lt_irrefl _ h2
    · exact lt_irrefl _ this
  have hshift : ∀ f : Fin (N + 1) → ℝ, ∑ k, f (k + 1) = ∑ k, f k := fun f =>
    Equiv.sum_comp (Equiv.addRight (1 : Fin (N + 1))) f
  have hgap : ∑ k, step T k = π := by
    simp only [step, Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift, sub_self, zero_add]
    simp
  have hsin := sin_step_pos (n := N + 1) (by omega)
  have hπM0 : 0 < π / M := div_pos pi_pos hM0
  have hπM : π / M < π := by rw [div_lt_iff₀ hM0]; nlinarith [pi_pos]
  -- logarithms of the consecutive minors
  have h1 : ∀ k, log m ≤ log (L k) + log (L (k + 1)) + 2 * log (sin (step T k)) := by
    intro k
    have hs := sin_pos_of_pos_of_lt_pi (hstep k).1 (hstep k).2.1
    have := log_le_log hmpos (h k (k + 1) (hne k))
    rw [← (hstep k).2.2, log_mul (mul_pos (hL _) (hL _)).ne' (by positivity), log_mul (hL _).ne' (hL _).ne', log_pow] at this
    exact_mod_cast this
  have h2 : (M : ℝ) * log m ≤ ∑ k, (2 * log (L k) + 2 * log (sin (step T k))) := by
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h1 k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hshift fun k => log (L k)] at this
    refine this.trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  -- slack of the tangent inequalities
  let s (k : Fin (N + 1)) : ℝ := log (2 / M) + (L k - 2 / M) / (2 / M) - log (L k)
  let t (k : Fin (N + 1)) : ℝ :=
    log (sin (π / M)) + cos (π / M) / sin (π / M) * (step T k - π / M) - log (sin (step T k))
  have hs0 : ∀ k, 0 ≤ s k := fun k => by
    have := log_le_tangent (show (0 : ℝ) < 2 / M by positivity) (hL k)
    simp only [s]; linarith
  have ht0 : ∀ k, 0 ≤ t k := fun k => by
    have := log_sin_le hπM0 hπM (hstep k).1 (hstep k).2.1
    simp only [t]; linarith
  have h3 : ∑ k, (2 * s k + 2 * t k) = M * log (regular (N + 1)) - ∑ k, (2 * log (L k) + 2 * log (sin (step T k))) := by
    rw [log_regular (by omega)]
    have a1 : ∑ k, (L k - 2 / M) / (2 / M) = 0 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← hM, mul_div_cancel₀ _ hM0.ne', sub_self, zero_div]
    have a2 : ∑ k, cos (π / M) / sin (π / M) * (step T k - π / M) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hgap, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← hM, mul_div_cancel₀ _ hM0.ne', sub_self, mul_zero]
    have a3 : ∀ x : ℝ, ∑ _k : Fin (N + 1), x = M * x := fun x => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [s, t, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, a1, a2, a3]
    ring
  have h4 : log (regular (N + 1)) ≤ log m := log_le_log hreg hm
  have h5 : M * log (regular (N + 1)) ≤ M * log m := mul_le_mul_of_nonneg_left h4 hM0.le
  have h6 : ∑ k, (2 * s k + 2 * t k) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun k _ => by linarith [hs0 k, ht0 k])
  have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by linarith [hs0 k, ht0 k]).1 h6
  refine ⟨?_, fun k => ?_, fun k => ?_⟩
  · have h8 : M * log m ≤ M * log (regular (N + 1)) := by linarith
    have h9 : log m ≤ log (regular (N + 1)) := le_of_mul_le_mul_left h8 hM0
    exact le_antisymm ((log_le_log_iff hmpos hreg).1 h9) hm
  · by_contra hne
    have := log_lt_tangent (show (0 : ℝ) < 2 / M by positivity) (hL k) hne
    have h8 := h7 k (Finset.mem_univ k)
    have h9 : 0 < s k := by simp only [s]; linarith
    linarith [ht0 k]
  · by_contra hne
    have := log_sin_lt hπM0 hπM (hstep k).1 (hstep k).2.1 hne
    have h8 := h7 k (Finset.mem_univ k)
    have h9 : 0 < t k := by simp only [t]; linarith
    linarith [hs0 k]

theorem angle_eq {N : ℕ} {T : Fin (N + 1) → ℝ} {δ : ℝ} (h : ∀ k, step T k = δ) (k : Fin (N + 1)) :
    T k = T 0 + (k : ℕ) * δ := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    have := h i.castSucc
    rw [step, if_neg (Fin.castSucc_lt_last i).ne, Fin.coeSucc_eq_succ, add_zero] at this
    rw [Fin.val_succ]
    rw [Fin.val_castSucc] at ih
    push_cast
    linarith

/-! ### Z2, step 8: the ties of the regular frame -/

/-- Two columns at cyclic distance `d` tie exactly when `d = 1` or `d = n - 1`. -/
theorem sin_tie {n d : ℕ} (hd : 1 ≤ d) (hdn : d + 1 ≤ n) :
    sin (π * d / n) ^ 2 = sin (π / n) ^ 2 ↔ d = 1 ∨ d + 1 = n := by
  have h0 := sin_step_pos (n := n) (by omega)
  have hn0 : (n : ℝ) ≠ 0 := by have : n ≠ 0 := by omega
                               exact_mod_cast this
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have h1 := sin_gt (n := n) (d := d) (by exact_mod_cast (by omega : 1 < d)) (by exact_mod_cast (by omega : d + 1 < n))
    nlinarith
  · rintro (rfl | h)
    · simp
    · have : π * d / n = π - π / n := by
        have : (d : ℝ) = n - 1 := by rw [← h]; push_cast; ring
        rw [this]; field_simp
      rw [this, sin_pi_sub]

/-- The set of cyclic neighbors `{e k, e (k+1)}`. -/
theorem exists_nbr {N : ℕ} (hN : 1 ≤ N) (e : Equiv.Perm (Fin (N + 1))) (k : Fin (N + 1)) :
    ∃ c : Fin 2 ↪o Fin (N + 1), Set.range c = {e k, e (k + 1)} := by
  have hne : e k ≠ e (k + 1) := by
    intro h
    have h := e.injective h
    by_cases hk : k = Fin.last N
    · rw [hk, Fin.last_add_one] at h
      have := congrArg Fin.val h
      simp at this
      omega
    · exact (Fin.lt_add_one_iff.2 (Fin.lt_last_iff_ne_last.2 hk)).ne h
  have h2 : ({e k, e (k + 1)} : Finset (Fin (N + 1))).card = 2 := Finset.card_pair hne
  exact ⟨Finset.orderEmbOfFin _ h2, by rw [Finset.range_orderEmbOfFin]; simp⟩

theorem range_two {n : ℕ} (c : Fin 2 ↪o Fin n) : Set.range c = {c 0, c 1} := by
  ext i
  simp [Fin.exists_fin_two, eq_comm]

theorem nbr_ncard {N : ℕ} (hN : 2 ≤ N) (e : Equiv.Perm (Fin (N + 1))) (S : Set (Fin 2 ↪o Fin (N + 1)))
    (hS : ∀ c, c ∈ S ↔ ∃ k, Set.range c = {e k, e (k + 1)}) : S.ncard = N + 1 := by
  choose g hg using exists_nbr (by omega : 1 ≤ N) e
  have hSg : S = Set.range g := by
    ext c
    rw [hS]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply DFunLike.coe_injective
      exact ((g k).strictMono.range_inj c.strictMono).1 ((hg k).trans hk.symm)
    · rintro ⟨k, rfl⟩
      exact ⟨k, hg k⟩
  have hinj : Function.Injective g := by
    intro a b hab
    have h := (hg a).symm.trans ((congrArg (fun c : Fin 2 ↪o Fin (N + 1) => Set.range c) hab).trans (hg b))
    by_contra hne
    have h1 : e a ∈ ({e b, e (b + 1)} : Set (Fin (N + 1))) := h ▸ Or.inl rfl
    have h2 : e b ∈ ({e a, e (a + 1)} : Set (Fin (N + 1))) := h ▸ Or.inl rfl
    have h3 : a = b + 1 := e.injective (h1.resolve_left fun h => hne (e.injective h))
    have h4 : b = a + 1 := e.injective (h2.resolve_left fun h => hne (e.injective h).symm)
    rw [h3, add_assoc] at h4
    have h5 : (1 + 1 : Fin (N + 1)) = 0 := by
      have : b + 0 = b + (1 + 1) := by rw [add_zero]; exact h4
      exact (add_left_cancel this).symm
    have h6 := congrArg Fin.val h5
    rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < N + 1)] at h6
    rw [Nat.mod_eq_of_lt (by omega)] at h6
    omega
  rw [hSg, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-! ### Z2, step 9: assembly -/

/-- For real frames with two rows, balance alone already forces the regular frame. -/
theorem two_rows_balanced (hn : 3 ≤ n) (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F * Fᴴ = 1) (hp : 0 < least F)
    (w : (Fin 2 ↪o Fin n) → ℝ) (hb : Balanced F w) :
    least F = 4 / (n : ℝ) ^ 2 * Real.sin (Real.pi / n) ^ 2 ∧ {c | minor F c = least F}.ncard = n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ρ, θ, h⟩ := exists_polar_frame F
  let e := Tuple.sort θ
  have he : StrictMono (θ ∘ e) := (Tuple.monotone_sort θ).strictMono_of_injective
    ((h.injective hp).comp e.injective)
  have hge := h.regular_le (by omega) hF hp hb e he
  have hrho := h.rho_ne (by omega) hp
  obtain ⟨hval, hL, hstep⟩ := cyclic (L := fun k => ρ (e k) ^ 2) (T := θ ∘ e) (m := least F) (by omega)
    (fun k => by have := hrho (e k); positivity) ((Equiv.sum_comp e fun i => ρ i ^ 2).trans (h.sum_sq hF)) he
    (fun k => h.nonneg _) (fun k => h.lt_pi _) (fun j k hjk => h.le_pair (e.injective.ne hjk)) hge
  refine ⟨hval, nbr_ncard (by omega) e _ fun c => ?_⟩
  have hang := angle_eq hstep
  have hM0 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  -- squared minor of two columns given by their places in the angular order
  have hpair : ∀ a b : Fin (N + 1), ρ (e a) ^ 2 * ρ (e b) ^ 2 * sin (θ (e b) - θ (e a)) ^ 2 =
      4 / ((N + 1 : ℕ) : ℝ) ^ 2 * sin (π * ((b : ℕ) - (a : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    intro a b
    have h1 := hL a
    have h2 := hL b
    have h3 := hang a
    have h4 := hang b
    simp only [Function.comp_apply] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    have : θ (e 0) + (b : ℕ) * (π / ((N + 1 : ℕ) : ℝ)) - (θ (e 0) + (a : ℕ) * (π / ((N + 1 : ℕ) : ℝ))) =
      π * ((b : ℕ) - (a : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by ring
    rw [this]
    ring
  have hiff : ∀ a b : Fin (N + 1), a < b → (ρ (e a) ^ 2 * ρ (e b) ^ 2 * sin (θ (e b) - θ (e a)) ^ 2 = least F ↔
      b = a + 1 ∨ a = b + 1) := by
    intro a b hab
    have hab' : (a : ℕ) < b := hab
    have hbN := b.is_lt
    rw [hpair, hval, regular, mul_right_inj' (by positivity), ← Nat.cast_sub hab'.le,
      sin_tie (by omega) (by omega)]
    constructor
    · rintro (h1 | h1)
      · left
        apply Fin.ext
        rw [Fin.val_add_one_of_lt (lt_of_lt_of_le hab (Fin.le_last b))]
        omega
      · right
        have hb : b = Fin.last N := Fin.ext (by rw [Fin.val_last]; omega)
        rw [hb, Fin.last_add_one]
        exact Fin.ext (by rw [Fin.val_zero]; omega)
    · rintro (h1 | h1)
      · left
        rw [h1, Fin.val_add_one_of_lt (lt_of_lt_of_le hab (Fin.le_last b))]
        omega
      · right
        by_cases hb : b = Fin.last N
        · rw [hb, Fin.last_add_one] at h1
          rw [h1, hb, Fin.val_last, Fin.val_zero]
          omega
        · have := Fin.lt_add_one_iff.2 (Fin.lt_last_iff_ne_last.2 hb)
          rw [← h1] at this
          exact absurd hab (lt_asymm this)
  obtain ⟨a, ha⟩ := e.surjective (c 0)
  obtain ⟨b, hb'⟩ := e.surjective (c 1)
  have hab : a ≠ b := by
    intro hh
    rw [hh, hb'] at ha
    exact absurd (c.injective ha) (by decide)
  have hmem : minor F c = least F ↔ b = a + 1 ∨ a = b + 1 := by
    rw [h.minor, ← ha, ← hb']
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact hiff a b hlt
    · rw [or_comm, ← hiff b a hlt, ← neg_sub (θ (e a)), sin_neg, neg_sq, mul_comm (ρ (e a) ^ 2)]
  rw [Set.mem_ofPred_eq, hmem, range_two, ← ha, ← hb']
  constructor
  · rintro (h1 | h1)
    · exact ⟨a, by rw [h1]⟩
    · exact ⟨b, by rw [h1, Set.pair_comm]⟩
  · rintro ⟨k, hk⟩
    have h1 : e a ∈ ({e k, e (k + 1)} : Set (Fin (N + 1))) := hk ▸ Or.inl rfl
    have h2 : e b ∈ ({e k, e (k + 1)} : Set (Fin (N + 1))) := hk ▸ Or.inr rfl
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> have h1 := e.injective h1 <;> have h2 := e.injective h2
    · exact absurd (h1.trans h2.symm) hab
    · left; rw [h1, h2]
    · right; rw [h1, h2]
    · exact absurd (h1.trans h2.symm) hab

/-- No real Parseval frame with two rows beats the regular value, so that value is the global maximum. -/
theorem two_rows_le (hn : 2 ≤ n) (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F * Fᴴ = 1) : least F ≤ regular n := by
  by_contra hcon
  push Not at hcon
  have hp : 0 < least F := (regular_pos hn).trans hcon
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ρ, θ, h⟩ := exists_polar_frame F
  let e := Tuple.sort θ
  have he : StrictMono (θ ∘ e) := (Tuple.monotone_sort θ).strictMono_of_injective
    ((h.injective hp).comp e.injective)
  have hrho := h.rho_ne hn hp
  have := (cyclic (L := fun k => ρ (e k) ^ 2) (T := θ ∘ e) (m := least F) (by omega)
    (fun k => by have := hrho (e k); positivity) ((Equiv.sum_comp e fun i => ρ i ^ 2).trans (h.sum_sq hF)) he
    (fun k => h.nonneg _) (fun k => h.lt_pi _) (fun j k hjk => h.le_pair (e.injective.ne hjk)) hcon.le).1
  exact hcon.ne' this

theorem two_rows_local_max (hn : 3 ≤ n) (F : Matrix (Fin 2) (Fin n) ℝ) (hF : F ∈ parseval ℝ 2 n)
    (hp : 0 < least F) (hmax : IsLocalMaxOn least (parseval ℝ 2 n) F) :
    least F = 4 / (n : ℝ) ^ 2 * Real.sin (Real.pi / n) ^ 2 ∧ {c | minor F c = least F}.ncard = n := by
  obtain ⟨w, hb⟩ := Proof.exists_balanced_of_isLocalMaxOn F hF hp hmax
  exact two_rows_balanced hn F hF hp w hb

end TwoRows

section Closed
variable {𝕂 : Type*} [RCLike 𝕂] {r n : ℕ}

/-! ### Z3: the closed bound -/

/-- What the closed problem gives at a balance: `K = P - J/n` is the Gram matrix of the centered points. -/
structure Closed (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) : Prop where
  par : F * Fᴴ = 1
  one : (Fᴴ * F) *ᵥ 1 = 1
  pos : 0 < least F
  tie : IsTieWeight F w
  bal : ∀ v : Fin n → 𝕂, (Fᴴ * F) *ᵥ v = v → ∑ i, v i = 0 → average F w *ᵥ v = v

/-- Gram matrix of the centered points. -/
noncomputable def gram (F : Matrix (Fin r) (Fin n) 𝕂) (i j : Fin n) : 𝕂 := (Fᴴ * F) i j - 1 / (n : 𝕂)

/-- Mean of row `i` of `Π_c`. -/
noncomputable def mean (F : Matrix (Fin r) (Fin n) 𝕂) (c : Fin r ↪o Fin n) (i : Fin n) : 𝕂 :=
  (∑ j, oblique F c i j) / (n : 𝕂)

variable {F : Matrix (Fin r) (Fin n) 𝕂} {w : (Fin r ↪o Fin n) → ℝ}

theorem proj_star (F : Matrix (Fin r) (Fin n) 𝕂) (i j : Fin n) : star ((Fᴴ * F) i j) = (Fᴴ * F) j i := by
  conv_rhs => rw [← proj_herm F]
  rfl

theorem gram_star (i j : Fin n) : star (gram F i j) = gram F j i := by
  rw [gram, star_sub, proj_star, gram, star_div₀, star_one, star_natCast]

theorem Closed.row_sum (h : Closed F w) (i : Fin n) : ∑ j, (Fᴴ * F) i j = 1 := by
  have := congrFun h.one i
  simpa [Matrix.mulVec, dotProduct] using this

theorem Closed.col_sum (h : Closed F w) (j : Fin n) : ∑ i, (Fᴴ * F) i j = 1 := by
  have := congrArg star (h.row_sum j)
  rw [star_sum, star_one] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => (proj_star F j i).symm

theorem cast_ne (i : Fin n) : (n : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 (by have := i.2; omega)

theorem Closed.gram_col_sum (h : Closed F w) (j : Fin n) : ∑ i, gram F i j = 0 := by
  simp only [gram, Finset.sum_sub_distrib, h.col_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [mul_one_div_cancel (cast_ne j), sub_self]

/-- The columns of `Π_c` sum to one. -/
theorem Closed.oblique_col_sum (h : Closed F w) (c : Fin r ↪o Fin n) (j : Fin n) : ∑ i, oblique F c i j = 1 := by
  have h1 : ∀ i j, (Fᴴ * F) i j = ∑ k, (Fᴴ * F) i k * oblique F c k j := fun i j => by
    conv_lhs => rw [← proj_mul_oblique F c (Proof.det_ne_zero F h.pos c), Matrix.mul_apply]
  have h2 := h.col_sum j
  simp only [h1 _ j] at h2
  rw [Finset.sum_comm] at h2
  simpa only [← Finset.sum_mul, h.col_sum, one_mul] using h2

theorem Closed.mean_sum (h : Closed F w) (c : Fin r ↪o Fin n) (i0 : Fin n) : ∑ i, mean F c i = 1 := by
  have hc : ∑ i, ∑ j, oblique F c i j = ∑ j, ∑ i, oblique F c i j := Finset.sum_comm
  simp only [mean, ← Finset.sum_div, hc]
  simp only [h.oblique_col_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (cast_ne i0)

theorem mean_of_notMem (c : Fin r ↪o Fin n) {i : Fin n} (hi : i ∉ Set.range c) : mean F c i = 0 := by
  rw [mean, Finset.sum_eq_zero fun j _ => Proof.oblique_apply_of_notMem F c hi j, zero_div]

theorem oblique_gram (hF : F * Fᴴ = 1) (c : Fin r ↪o Fin n) (i j : Fin n) :
    ∑ k, oblique F c i k * gram F k j = oblique F c i j - mean F c i := by
  have : ∑ k, oblique F c i k * (Fᴴ * F) k j = oblique F c i j := by
    conv_rhs => rw [← oblique_mul_proj F hF c, Matrix.mul_apply]
  simp only [gram, mul_sub, Finset.sum_sub_distrib, this, ← Finset.sum_mul, mean]
  ring

/-- Balance in terms of the centered points. -/
theorem Closed.gram_eq (h : Closed F w) (i j : Fin n) :
    gram F i j = ∑ c, (w c : 𝕂) * (oblique F c i j - mean F c i) := by
  have h1 : (Fᴴ * F) *ᵥ (fun k => gram F k j) = fun k => gram F k j := by
    ext i
    have e : ∑ k, (Fᴴ * F) i k * (Fᴴ * F) k j = (Fᴴ * F) i j := by
      conv_rhs => rw [← proj_idem F h.par, Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct, gram, mul_sub, Finset.sum_sub_distrib, e, ← Finset.sum_mul, h.row_sum,
      one_mul]
  have h2 := congrFun (h.bal _ h1 (h.gram_col_sum j)) i
  rw [← h2]
  simp only [Matrix.mulVec, dotProduct, average_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← oblique_gram h.par, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `c` is the only weighted set that meets `c`. -/
def Alone (w : (Fin r ↪o Fin n) → ℝ) (c : Fin r ↪o Fin n) : Prop :=
  w c ≠ 0 ∧ ∀ i ∈ Set.range c, ∀ d, w d ≠ 0 → i ∈ Set.range d → d = c

theorem Closed.alone_eq (h : Closed F w) {c : Fin r ↪o Fin n} (hc : Alone w c) {i : Fin n}
    (hi : i ∈ Set.range c) (j : Fin n) : gram F i j = (w c : 𝕂) * (oblique F c i j - mean F c i) := by
  rw [h.gram_eq]
  refine Finset.sum_eq_single c (fun d _ hd => ?_) fun h => absurd (Finset.mem_univ c) h
  by_cases hw : w d = 0
  · simp [hw]
  · have : i ∉ Set.range d := fun hh => hd (hc.2 i hi d hw hh)
    rw [Proof.oblique_apply_of_notMem F d this, mean_of_notMem d this, sub_zero, mul_zero]

/-- The rows of `Π_c` in an isolated set all have mean `1/r`: the set is a centered simplex. -/
theorem Closed.alone_mean (h : Closed F w) {c : Fin r ↪o Fin n} (hc : Alone w c) {i : Fin n}
    (hi : i ∈ Set.range c) : mean F c i = 1 / (r : 𝕂) := by
  classical
  have hdet := Proof.det_ne_zero F h.pos c
  have hw : (w c : 𝕂) ≠ 0 := RCLike.ofReal_ne_zero.2 hc.1
  have hws : star (w c : 𝕂) = (w c : 𝕂) := RCLike.conj_ofReal _
  have h1 : ∀ i ∈ Set.range c, star (mean F c i) = mean F c i := by
    intro i hi
    have e := h.alone_eq hc hi i
    rw [oblique_apply_col F c hdet hi, if_pos rfl] at e
    have e' := gram_star (F := F) i i
    rw [e, star_mul', hws, star_sub, star_one] at e'
    have := mul_left_cancel₀ hw e'
    linear_combination -this
  have h2 : ∀ j ∈ Set.range c, mean F c j = mean F c i := by
    intro j hj
    by_cases hij : i = j
    · rw [hij]
    have e := h.alone_eq hc hi j
    rw [oblique_apply_col F c hdet hj, if_neg hij] at e
    have e2 := h.alone_eq hc hj i
    rw [oblique_apply_col F c hdet hi, if_neg (Ne.symm hij)] at e2
    have e' := gram_star (F := F) i j
    rw [e, e2, star_mul', hws, star_sub, star_zero, h1 i hi] at e'
    have := mul_left_cancel₀ hw e'
    linear_combination this
  have h3 := h.mean_sum c i
  have h4 : ∑ j, mean F c j = ∑ j ∈ Finset.univ.filter (fun j => j ∈ Set.range c), mean F c i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · exact h2 j hj
    · exact mean_of_notMem c hj
  rw [h4, Finset.sum_const, card_range, nsmul_eq_mul] at h3
  exact eq_one_div_of_mul_eq_one_right h3

/-- Squared norm of a vertex of an isolated set. -/
theorem Closed.alone_inside (h : Closed F w) {c : Fin r ↪o Fin n} (hc : Alone w c) {i : Fin n}
    (hi : i ∈ Set.range c) : gram F i i = ((w c * (1 - 1 / r) : ℝ) : 𝕂) := by
  rw [h.alone_eq hc hi, h.alone_mean hc hi, oblique_apply_col F c (Proof.det_ne_zero F h.pos c) hi, if_pos rfl]
  push_cast
  ring

/-- Every point outside an isolated set is farther from the centroid. -/
theorem Closed.alone_outside (h : Closed F w) {c : Fin r ↪o Fin n} (hc : Alone w c) {j : Fin n}
    (hj : j ∉ Set.range c) : ∃ y : ℝ, gram F j j = (y : 𝕂) ∧ w c * (r - 1 / r) ≤ y := by
  classical
  have hpos : 0 < w c := lt_of_le_of_ne (h.tie.1 c) (Ne.symm hc.1)
  set S := Finset.univ.filter (fun k => k ∈ Set.range c) with hS
  have hmem : ∀ k ∈ S, k ∈ Set.range c := fun k hk => (Finset.mem_filter.1 hk).2
  have hcard : S.card = r := card_range c
  have hr0 : (r : 𝕂) ≠ 0 := by
    intro h0
    have hr : r = 0 := Nat.cast_eq_zero.1 h0
    subst hr
    have h1 := h.mean_sum c j
    rw [Finset.sum_eq_zero fun k _ => mean_of_notMem c (by rintro ⟨x, -⟩; exact x.elim0)] at h1
    exact zero_ne_one h1
  have hrR : (r : ℝ) ≠ 0 := by
    intro h0
    exact hr0 (by exact_mod_cast h0)
  have hoff : ∀ (f : Fin n → 𝕂), (∀ k, k ∉ Set.range c → f k = 0) → ∑ k ∈ S, f k = ∑ k, f k := fun f hf =>
    Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hf k fun hh => hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, hh⟩)
  have hob : ∑ k ∈ S, oblique F c k j = 1 := by
    rw [hoff _ fun k hk => Proof.oblique_apply_of_notMem F c hk j, h.oblique_col_sum]
  -- centroid of the isolated set
  have hcen : ∑ k ∈ S, gram F k j = 0 := by
    rw [Finset.sum_congr rfl fun k hk => by rw [h.alone_eq hc (hmem k hk), h.alone_mean hc (hmem k hk)],
      ← Finset.mul_sum, Finset.sum_sub_distrib, hob, Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div_cancel hr0,
      sub_self, mul_zero]
  have hcen' : ∑ k ∈ S, gram F j k = 0 := by
    have := congrArg star hcen
    rw [star_sum, star_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => (gram_star k j).symm
  -- isotropy of the isolated set
  have hiso : ∑ k ∈ S, gram F j k * gram F k j = (w c : 𝕂) * gram F j j := by
    have e1 : ∑ k ∈ S, gram F j k * oblique F c k j = gram F j j := by
      rw [hoff _ fun k hk => by rw [Proof.oblique_apply_of_notMem F c hk j, mul_zero]]
      have : ∑ k, (Fᴴ * F) j k * oblique F c k j = (Fᴴ * F) j j := by
        conv_rhs => rw [← proj_mul_oblique F c (Proof.det_ne_zero F h.pos c), Matrix.mul_apply]
      simp only [gram, sub_mul, Finset.sum_sub_distrib, this, ← Finset.mul_sum, h.oblique_col_sum, mul_one]
    have e2 : ∀ k ∈ S, gram F j k * gram F k j =
        (w c : 𝕂) * (gram F j k * oblique F c k j) - (w c : 𝕂) * (1 / r) * gram F j k := by
      intro k hk
      rw [h.alone_eq hc (hmem k hk) j, h.alone_mean hc (hmem k hk)]
      ring
    rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e1, hcen', mul_zero,
      sub_zero]
  have hsq : ∑ k ∈ S, gram F j k * gram F k j = ((w c ^ 2 * (∑ k ∈ S, ‖oblique F c k j‖ ^ 2 - 1 / r) : ℝ) : 𝕂) := by
    have e2 : ∀ k ∈ S, gram F j k * gram F k j = (w c : 𝕂) ^ 2 * (star (oblique F c k j) * oblique F c k j
        - 1 / r * oblique F c k j - 1 / r * star (oblique F c k j) + 1 / r * (1 / r)) := by
      intro k hk
      have hws : star (w c : 𝕂) = (w c : 𝕂) := RCLike.conj_ofReal _
      rw [← gram_star k j, h.alone_eq hc (hmem k hk) j, h.alone_mean hc (hmem k hk), star_mul', hws, star_sub,
        star_div₀, star_one, star_natCast]
      ring
    have hob' : ∑ k ∈ S, star (oblique F c k j) = 1 := by rw [← star_sum, hob, star_one]
    have hn : ∀ k ∈ S, star (oblique F c k j) * oblique F c k j = ((‖oblique F c k j‖ ^ 2 : ℝ) : 𝕂) := by
      intro k _
      rw [RCLike.star_def, RCLike.conj_mul]; push_cast; rfl
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hob, hob', Finset.sum_congr rfl hn, Finset.sum_const,
      hcard, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hr0]
    push_cast
    ring
  refine ⟨w c * (∑ k ∈ S, ‖oblique F c k j‖ ^ 2 - 1 / r), ?_, ?_⟩
  · have hw : (w c : 𝕂) ≠ 0 := RCLike.ofReal_ne_zero.2 hc.1
    apply mul_left_cancel₀ hw
    rw [← hiso, hsq]
    push_cast
    ring
  · refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) hpos.le
    have : ∑ _k ∈ S, (1 : ℝ) ≤ ∑ k ∈ S, ‖oblique F c k j‖ ^ 2 := by
      refine Finset.sum_le_sum fun k hk => ?_
      have := one_le_norm_oblique F h.pos c (h.tie.2.2 c hc.1) (hmem k hk) hj
      nlinarith
    simpa [hcard] using this

theorem gap (hr : 1 < r) {a b : ℝ} (ha : 0 < a) (h : b * (r - 1 / r) ≤ a * (1 - 1 / r)) : b < a := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  have h1 : (0 : ℝ) < 1 - 1 / r := by
    rw [sub_pos, div_lt_one (by linarith)]; exact hr'
  by_contra hcon
  push Not at hcon
  have : a * (1 - 1 / r) < b * (r - 1 / r) := by
    have h2 : a * (1 - 1 / (r : ℝ)) ≤ b * (1 - 1 / r) := mul_le_mul_of_nonneg_right hcon h1.le
    have h3 : b * (1 - 1 / (r : ℝ)) < b * (r - 1 / r) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith
  linarith

/-- There is at most one isolated set. -/
theorem Closed.alone_unique (h : Closed F w) (hr : 1 < r) {c d : Fin r ↪o Fin n} (hc : Alone w c) (hd : Alone w d) :
    c = d := by
  by_contra hcd
  have key : ∀ {c d : Fin r ↪o Fin n}, Alone w c → Alone w d → c ≠ d → w c < w d := by
    intro c d hc hd hcd
    let j := d ⟨0, by omega⟩
    have hj : j ∈ Set.range d := ⟨_, rfl⟩
    have hjc : j ∉ Set.range c := fun hh => hcd (hd.2 j hj c hc.1 hh)
    obtain ⟨y, hy, hle⟩ := h.alone_outside hc hjc
    rw [h.alone_inside hd hj] at hy
    have := RCLike.ofReal_injective hy
    exact gap hr (lt_of_le_of_ne (h.tie.1 d) (Ne.symm hd.1)) (this ▸ hle)
  exact lt_asymm (key hc hd hcd) (key hd hc (Ne.symm hcd))

/-- A point in no weighted set sits at the centroid. -/
theorem Closed.uncovered (h : Closed F w) {i : Fin n} (hi : ∀ c, w c ≠ 0 → i ∉ Set.range c) (j : Fin n) :
    gram F i j = 0 := by
  rw [h.gram_eq]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : w c = 0
  · simp [hc]
  · rw [Proof.oblique_apply_of_notMem F c (hi c hc), mean_of_notMem c (hi c hc), sub_zero, mul_zero]

theorem Closed.uncovered_unique (h : Closed F w) (hr : 1 < r) (hrn : r ≤ n) {i j : Fin n}
    (hi : ∀ c, w c ≠ 0 → i ∉ Set.range c) (hj : ∀ c, w c ≠ 0 → j ∉ Set.range c) : i = j := by
  by_contra hij
  refine not_proportional F h.par h.pos hr hrn hij 1 fun k => ?_
  have h1 : gram F k i = 0 := by rw [← gram_star, h.uncovered hi, star_zero]
  have h2 : gram F k j = 0 := by rw [← gram_star, h.uncovered hj, star_zero]
  rw [gram] at h1 h2
  linear_combination h1 - h2

theorem Closed.not_both (h : Closed F w) (hr : 1 < r) {i : Fin n} {c : Fin r ↪o Fin n}
    (hi : ∀ c, w c ≠ 0 → i ∉ Set.range c) (hc : Alone w c) : False := by
  obtain ⟨y, hy, hle⟩ := h.alone_outside hc (hi c hc.1)
  rw [h.uncovered hi] at hy
  have hy0 : y = 0 := by
    have : (y : 𝕂) = 0 := hy.symm
    exact RCLike.ofReal_eq_zero.1 this
  have hpos : 0 < w c := lt_of_le_of_ne (h.tie.1 c) (Ne.symm hc.1)
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  have h1 : 1 / (r : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hr'
  have : 0 < w c * (r - 1 / r) := mul_pos hpos (by linarith)
  linarith

/-- Double count for the closed bound: at most one set has only private points, at most one point is on no set, and
not both happen. -/
theorem count_closed {α : Type*} [DecidableEq α] (S : Finset α) (R : Fin n → α → Prop) (q : ℕ)
    [∀ i, DecidablePred (R i)] (hq : ∀ c ∈ S, (Finset.univ.filter fun i => R i c).card = q)
    (h0 : ∀ i j, (∀ c ∈ S, ¬ R i c) → (∀ c ∈ S, ¬ R j c) → i = j)
    (h1 : ∀ c ∈ S, ∀ d ∈ S, (∀ i, R i c → ∀ e ∈ S, R i e → e = c) → (∀ i, R i d → ∀ e ∈ S, R i e → e = d) → c = d)
    (h2 : ∀ i, (∀ c ∈ S, ¬ R i c) → ∀ d ∈ S, ¬ ∀ j, R j d → ∀ e ∈ S, R j e → e = d) :
    2 * n + S.card ≤ 2 * (q * S.card) + 2 := by
  classical
  let deg (i : Fin n) := (S.filter (R i)).card
  have hsum : ∑ i, deg i = q * S.card := by
    have : ∑ i, deg i = ∑ c ∈ S, (Finset.univ.filter fun i => R i c).card := by
      simp only [deg, Finset.card_filter]
      exact Finset.sum_comm
    rw [this, Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, mul_comm]
  let A := S.filter fun c => ∀ i, R i c → ∀ e ∈ S, R i e → e = c
  let U := Finset.univ.filter fun i => deg i = 0
  have hdeg0 : ∀ i, deg i = 0 → ∀ c ∈ S, ¬ R i c := fun i hi c hc hR => by
    have : c ∈ S.filter (R i) := Finset.mem_filter.2 ⟨hc, hR⟩
    rw [Finset.card_eq_zero.1 hi] at this
    exact absurd this (Finset.notMem_empty c)
  have hA : A.card ≤ 1 := Finset.card_le_one.2 fun c hc d hd => by
    rw [Finset.mem_filter] at hc hd
    exact h1 c hc.1 d hd.1 hc.2 hd.2
  have hU : U.card ≤ 1 := Finset.card_le_one.2 fun i hi j hj => by
    rw [Finset.mem_filter] at hi hj
    exact h0 i j (hdeg0 i hi.2) (hdeg0 j hj.2)
  have hAU : A.card + U.card ≤ 1 := by
    by_contra hcon
    have hA1 : 0 < A.card := by omega
    have hU1 : 0 < U.card := by omega
    obtain ⟨c, hc⟩ := Finset.card_pos.1 hA1
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hU1
    rw [Finset.mem_filter] at hc hi
    exact h2 i (hdeg0 i hi.2) c hc.1 hc.2
  -- the other sets each have a shared point
  let T := Finset.univ.filter fun i => 2 ≤ deg i
  have hcov : S.card ≤ A.card + ∑ i ∈ T, deg i := by
    have hsub : S ⊆ A ∪ T.biUnion fun i => S.filter (R i) := by
      intro c hc
      by_cases hcA : c ∈ A
      · exact Finset.mem_union_left _ hcA
      · apply Finset.mem_union_right
        have : ¬ ∀ i, R i c → ∀ e ∈ S, R i e → e = c := fun h => hcA (Finset.mem_filter.2 ⟨hc, h⟩)
        push Not at this
        obtain ⟨i, hi, e, he, hie, hne⟩ := this
        refine Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Finset.mem_filter.2 ⟨hc, hi⟩⟩
        exact Finset.one_lt_card.2 ⟨e, Finset.mem_filter.2 ⟨he, hie⟩, c, Finset.mem_filter.2 ⟨hc, hi⟩, hne⟩
    calc S.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left Finset.card_biUnion_le _
  have hT : ∑ i ∈ T, deg i + ∑ _i : Fin n, 2 ≤ ∑ i, (2 * deg i + 2 * if deg i = 0 then 1 else 0) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, ← Finset.card_filter] at hT
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hT
  have hU' : (Finset.univ.filter fun i => deg i = 0).card = U.card := rfl
  rw [hU'] at hT
  omega

theorem closed_bound (F : Matrix (Fin r) (Fin n) 𝕂) (w : (Fin r ↪o Fin n) → ℝ) (hF : F ∈ closedParseval 𝕂 r n)
    (hr : 1 < r) (_hrn : r < n) (hp : 0 < least F) (hw : IsTieWeight F w)
    (hb : ∀ v : Fin n → 𝕂, (Fᴴ * F) *ᵥ v = v → ∑ i, v i = 0 → average F w *ᵥ v = v) :
    2 * (n - 1) ≤ (2 * r - 1) * (support w).ncard := by
  classical
  have h : Closed F w := ⟨hF.1, hF.2, hp, hw, hb⟩
  obtain ⟨c0, -⟩ := exists_emb_of_tieWeight hw
  have hrn := le_of_emb c0
  rw [ncard_support]
  set S := Finset.univ.filter fun c => w c ≠ 0 with hS
  have hmem : ∀ c, c ∈ S ↔ w c ≠ 0 := fun c => by simp [hS]
  have key := count_closed S (fun i (c : Fin r ↪o Fin n) => i ∈ Set.range c) r (fun c _ => card_range c)
    (fun i j hi hj => h.uncovered_unique hr hrn (fun c hc => hi c ((hmem c).2 hc)) fun c hc => hj c ((hmem c).2 hc))
    (fun c hc d hd h1 h2 => h.alone_unique hr
      ⟨(hmem c).1 hc, fun i hi e he hie => h1 i hi e ((hmem e).2 he) hie⟩
      ⟨(hmem d).1 hd, fun i hi e he hie => h2 i hi e ((hmem e).2 he) hie⟩)
    (fun i hi d hd h1 => h.not_both hr (fun c hc => hi c ((hmem c).2 hc))
      ⟨(hmem d).1 hd, fun i hi e he hie => h1 i hi e ((hmem e).2 he) hie⟩)
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  have e : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
  rw [e]
  have : 2 * ((q + 1) * S.card) = (2 * q + 1) * S.card + S.card := by ring
  omega

end Closed

end TieCount.Proof
