import CenteredCodimTwo.Statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The dictionary between centered frames and unit vectors with entry sum zero, and the squared minors. Only the pinned
definitions are used, never a pinned theorem.
-/
namespace CenteredCodimTwoProof
open Matrix
open CenteredCodimTwo (minor least parseval centered IsSpacing)

variable {r : ℕ}

theorem n_pos (r : ℕ) : (0 : ℝ) < (r : ℝ) + 2 := by positivity

theorem gram_apply {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) : (Fᴴ * F) i j = ∑ a, F a i * F a j := by
  simp [Matrix.mul_apply]

theorem mem_centered {F : Matrix (Fin r) (Fin (r + 2)) ℝ} :
    F ∈ centered r ↔ (∀ a b, ∑ k, F a k * F b k = if a = b then 1 else 0) ∧ ∀ a, ∑ k, F a k = 0 := by
  constructor
  · rintro ⟨h, h0⟩
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · have := congrFun (congrFun h a) b
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    · simpa [Matrix.mulVec, dotProduct] using congrFun h0 a
  · rintro ⟨h, h0⟩
    refine ⟨?_, ?_⟩
    · change F * Fᴴ = 1
      ext a b
      simpa [Matrix.mul_apply, Matrix.one_apply] using h a b
    · funext a
      simpa [Matrix.mulVec, dotProduct] using h0 a

/-- Fewer than `n` vectors in `ℝ ^ n` are orthogonal to a common unit vector. -/
theorem exists_unit_orth {ι : Type*} [Fintype ι] {n : ℕ} (v : ι → Fin n → ℝ) (h : Fintype.card ι < n) :
    ∃ t : Fin n → ℝ, ∑ j, t j ^ 2 = 1 ∧ ∀ i, ∑ j, v i j * t j = 0 := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin n) (by simpa using h.le)
  have hs : ¬ Function.Surjective f := fun hs => by
    have := Fintype.card_le_of_surjective f hs
    rw [Fintype.card_fin] at this
    omega
  simp only [Function.Surjective, not_forall] at hs
  obtain ⟨a, ha⟩ := hs
  let M : Matrix (Fin n) (Fin n) ℝ := Function.extend f v 0
  have hM : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero a fun j => by
    change Function.extend f v 0 a j = 0
    rw [Function.extend_apply' _ _ _ ha]
    rfl
  obtain ⟨u, hu, hMu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  have hv : ∀ i, ∑ j, v i j * u j = 0 := fun i => by
    have := congrFun hMu (f i)
    change ∑ j, Function.extend f v 0 (f i) j * u j = 0 at this
    rwa [f.injective.extend_apply] at this
  have hpos : 0 < ∑ j, u j ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) fun h0 => hu ?_
    funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (u j)).mp h0.symm j (Finset.mem_univ j)
    simpa using this
  refine ⟨fun j => u j / √(∑ j, u j ^ 2), ?_, fun i => ?_⟩
  · simp_rw [div_pow, Real.sq_sqrt hpos.le, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hpos.ne'
  · simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, hv i, zero_mul]

/-- A frame and `t` fit together exactly when the rows of `F`, the normalized all-ones vector and `t` are an
orthonormal basis. -/
theorem isSpacing_iff (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (t : Fin (r + 2) → ℝ) :
    IsSpacing F t ↔ F ∈ centered r ∧ ∑ i, t i = 0 ∧ ∑ i, t i ^ 2 = 1 ∧ ∀ a, ∑ k, F a k * t k = 0 := by
  have hn := n_pos r
  let U : Matrix (Fin r ⊕ Fin 2) (Fin (r + 2)) ℝ := Matrix.of (Sum.elim F ![fun _ => 1 / ((r : ℝ) + 2), t])
  let V : Matrix (Fin (r + 2)) (Fin r ⊕ Fin 2) ℝ := (Matrix.of (Sum.elim F ![fun _ => 1, t]))ᵀ
  have U1 : ∀ a k, U (.inl a) k = F a k := fun _ _ => rfl
  have U2 : ∀ k, U (.inr 0) k = 1 / ((r : ℝ) + 2) := fun _ => rfl
  have U3 : ∀ k, U (.inr 1) k = t k := fun _ => rfl
  have V1 : ∀ a k, V k (.inl a) = F a k := fun _ _ => rfl
  have V2 : ∀ k, V k (.inr 0) = 1 := fun _ => rfl
  have V3 : ∀ k, V k (.inr 1) = t k := fun _ => rfl
  have hc : U * V = 1 ↔ V * U = 1 := Matrix.mul_eq_one_comm_of_equiv finSumFinEquiv
  have hVU : V * U = 1 ↔ ∀ i j, (Fᴴ * F) i j = (if i = j then 1 else 0) - 1 / ((r : ℝ) + 2) - t i * t j := by
    rw [← Matrix.ext_iff]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [gram_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]
    simp only [U1, U2, U3, V1, V2, V3, one_mul]
    constructor <;> intro h <;> linarith
  have hU : ∀ x y, (U * V) x y = ∑ k, U x k * V k y := fun x y => Matrix.mul_apply
  clear_value U V
  constructor
  · rintro ⟨h0, h1, h⟩
    have hUV := hc.mpr (hVU.mpr h)
    have key : ∀ x y, ∑ k, U x k * V k y = if x = y then 1 else 0 := fun x y => by
      rw [← hU, hUV, Matrix.one_apply]
    refine ⟨mem_centered.mpr ⟨fun a b => ?_, fun a => ?_⟩, h0, h1, fun a => ?_⟩
    · simpa [U1, V1] using key (.inl a) (.inl b)
    · simpa [U1, V2] using key (.inl a) (.inr 0)
    · simpa [U1, V3] using key (.inl a) (.inr 1)
  · rintro ⟨hF, h0, h1, hFt⟩
    obtain ⟨hF, hF0⟩ := mem_centered.mp hF
    refine ⟨h0, h1, hVU.mp (hc.mp ?_)⟩
    have h1' : ∑ k, t k * t k = 1 := by simpa [sq] using h1
    have hFt' : ∀ b, ∑ k, t k * F b k = 0 := fun b => by simpa [mul_comm] using hFt b
    have k00 : ∑ k, U (.inr 0) k * V k (.inr 0) = 1 := by
      simp only [U2, V2, mul_one]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact mul_one_div_cancel hn.ne'
    ext x y
    rw [hU]
    rcases x with a | x <;> rcases y with b | y
    · simpa [U1, V1, Matrix.one_apply] using hF a b
    · revert y
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · simpa [U1, V2] using hF0 a
      · simpa [U1, V3] using hFt a
    · revert x
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · simp only [U2, V1, ← Finset.mul_sum, hF0, mul_zero]
        simp
      · simpa [U3, V1] using hFt' b
    · revert x y
      refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
      · simpa using k00
      · simp only [U2, V3, ← Finset.mul_sum, h0, mul_zero]
        simp
      · simp only [U3, V2, mul_one, h0]
        simp
      · simpa [U3, V3] using h1'

theorem exists_spacing (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (hF : F ∈ centered r) : ∃ t, IsSpacing F t := by
  obtain ⟨t, h1, h⟩ := exists_unit_orth (Sum.elim F fun _ : Unit => fun _ => (1 : ℝ)) (by simp)
  refine ⟨t, (isSpacing_iff F t).mpr ⟨hF, ?_, h1, fun a => h (.inl a)⟩⟩
  have h2 : ∑ j, (1 : ℝ) * t j = 0 := h (.inr ())
  simpa using h2

theorem exists_frame_of_spacing (t : Fin (r + 2) → ℝ) (h0 : ∑ i, t i = 0) (h1 : ∑ i, t i ^ 2 = 1) :
    ∃ F ∈ centered r, IsSpacing F t := by
  have key : ∀ k ≤ r, ∃ F : Fin k → Fin (r + 2) → ℝ, (∀ a b, ∑ j, F a j * F b j = if a = b then 1 else 0) ∧
      (∀ a, ∑ j, F a j = 0) ∧ ∀ a, ∑ j, F a j * t j = 0 := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨F, hF, hF0, hFt⟩ := ih (by omega)
      obtain ⟨u, hu1, hu⟩ := exists_unit_orth (Sum.elim F ![fun _ => (1 : ℝ), t]) (by simp; omega)
      have hu0 : ∑ j, u j = 0 := by simpa using hu (.inr 0)
      have hut : ∑ j, u j * t j = 0 := by simpa [mul_comm] using hu (.inr 1)
      have huF : ∀ a, ∑ j, F a j * u j = 0 := fun a => hu (.inl a)
      refine ⟨Fin.cons u F, fun a b => ?_, fun a => ?_, fun a => ?_⟩
      · refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
        · simpa [sq] using hu1
        · simpa [mul_comm, (Fin.succ_ne_zero b).symm] using huF b
        · simpa [Fin.succ_ne_zero a] using huF a
        · simpa using hF a b
      · refine Fin.cases ?_ (fun a => ?_) a
        · simpa using hu0
        · simpa using hF0 a
      · refine Fin.cases ?_ (fun a => ?_) a
        · simpa using hut
        · simpa using hFt a
  obtain ⟨F, hF, hF0, hFt⟩ := key r le_rfl
  have hc : Matrix.of F ∈ centered r := mem_centered.mpr ⟨hF, hF0⟩
  exact ⟨Matrix.of F, hc, (isSpacing_iff _ t).mpr ⟨hc, h0, h1, hFt⟩⟩

theorem map_eq_compl (c : Fin r ↪o Fin (r + 2)) {i j : Fin (r + 2)} (hc : Set.range c = {i, j}ᶜ) :
    Finset.univ.map c.toEmbedding = ({i, j} : Finset (Fin (r + 2)))ᶜ := by
  ext x
  have := Set.ext_iff.mp hc x
  simpa using this

/-- The range hypothesis alone forces `i ≠ j`. -/
theorem ne_of_range (c : Fin r ↪o Fin (r + 2)) {i j : Fin (r + 2)} (hc : Set.range c = {i, j}ᶜ) : i ≠ j := by
  rintro rfl
  have := congrArg Finset.card (map_eq_compl c hc)
  rw [Finset.card_map, Finset.card_compl] at this
  simp at this

/-- The squared minor, from `IsSpacing` and the range alone: `F_cᵀ F_c = 1 - A B` with `A`, `B` of size `r × 2`,
`2 × r`, and `det (1 - A B) = det (1 - B A)` is a `2 × 2` determinant. -/
theorem minor_eq (F : Matrix (Fin r) (Fin (r + 2)) ℝ) (t : Fin (r + 2) → ℝ) (ht : IsSpacing F t)
    (c : Fin r ↪o Fin (r + 2)) {i j : Fin (r + 2)} (hc : Set.range c = {i, j}ᶜ) :
    minor F c = (t j - t i) ^ 2 / ((r : ℝ) + 2) := by
  have hn := n_pos r
  have hij := ne_of_range c hc
  obtain ⟨h0, h1, hP⟩ := ht
  have hsum : ∀ g : Fin (r + 2) → ℝ, ∑ k, g (c k) = ∑ x, g x - g i - g j := fun g => by
    have h2 := Finset.sum_map Finset.univ c.toEmbedding g
    rw [map_eq_compl c hc] at h2
    have h3 := Finset.sum_add_sum_compl ({i, j} : Finset (Fin (r + 2))) g
    rw [Finset.sum_pair hij, h2] at h3
    change g i + g j + ∑ k, g (c k) = _ at h3
    linarith
  let A : Matrix (Fin r) (Fin 2) ℝ := Matrix.of fun k => ![1 / ((r : ℝ) + 2), t (c k)]
  let B : Matrix (Fin 2) (Fin r) ℝ := Matrix.of ![fun _ => 1, fun k => t (c k)]
  have hM : (F.submatrix id c)ᵀ * F.submatrix id c = 1 - A * B := by
    ext k l
    have h := hP (c k) (c l)
    rw [gram_apply] at h
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    simp only [A, B, Matrix.transpose_apply, Matrix.submatrix_apply, id, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, h, c.injective.eq_iff]
    ring
  have hdet : minor F c = (1 - B * A).det := by
    rw [← Matrix.det_one_sub_mul_comm, ← hM, Matrix.det_mul, Matrix.det_transpose, minor, Real.norm_eq_abs, sq_abs, sq]
  have h1' : ∑ k, t k * t k = 1 := by simpa [sq] using h1
  have e00 : (B * A) 0 0 = 1 - 1 / ((r : ℝ) + 2) - 1 / ((r : ℝ) + 2) := by
    rw [Matrix.mul_apply]
    refine (hsum fun _ => 1 * (1 / ((r : ℝ) + 2))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have e01 : (B * A) 0 1 = 0 - t i - t j := by
    rw [Matrix.mul_apply, ← h0]
    refine (hsum fun x => 1 * t x).trans ?_
    simp only [one_mul]
  have e10 : (B * A) 1 0 = (0 - t i - t j) * (1 / ((r : ℝ) + 2)) := by
    rw [Matrix.mul_apply, ← h0]
    refine (hsum fun x => t x * (1 / ((r : ℝ) + 2))).trans ?_
    rw [← Finset.sum_mul]
    ring
  have e11 : (B * A) 1 1 = 1 - t i * t i - t j * t j := by
    rw [Matrix.mul_apply, ← h1']
    exact hsum fun x => t x * t x
  rw [hdet, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, e00, e01, e10, e11, Matrix.one_apply]
  simp
  field_simp
  ring

/-! ### The least squared minor -/

theorem least_nonneg {n : ℕ} (F : Matrix (Fin r) (Fin n) ℝ) : 0 ≤ least F :=
  Real.iInf_nonneg fun _ => sq_nonneg _

theorem exists_emb {i j : Fin (r + 2)} (hij : i ≠ j) : ∃ c : Fin r ↪o Fin (r + 2), Set.range c = {i, j}ᶜ := by
  have h : (({i, j} : Finset (Fin (r + 2)))ᶜ).card = r := by
    rw [Finset.card_compl, Finset.card_pair hij, Fintype.card_fin]
    omega
  exact ⟨Finset.orderEmbOfFin _ h, by rw [Finset.range_orderEmbOfFin, Finset.coe_compl, Finset.coe_pair]⟩

theorem least_le {F : Matrix (Fin r) (Fin (r + 2)) ℝ} {t : Fin (r + 2) → ℝ} (ht : IsSpacing F t) {i j : Fin (r + 2)}
    (hij : i ≠ j) : least F ≤ (t j - t i) ^ 2 / ((r : ℝ) + 2) := by
  obtain ⟨c, hc⟩ := exists_emb hij
  rw [← CenteredCodimTwoProof.minor_eq F t ht c hc]
  exact ciInf_le (Set.finite_range _).bddBelow c

theorem le_least {F : Matrix (Fin r) (Fin (r + 2)) ℝ} {t : Fin (r + 2) → ℝ} (ht : IsSpacing F t) {x : ℝ}
    (h : ∀ i j, i ≠ j → x ≤ (t j - t i) ^ 2 / ((r : ℝ) + 2)) : x ≤ least F := by
  obtain ⟨c0, -⟩ := exists_emb (r := r) (i := 0) (j := 1) (by simp)
  have : Nonempty (Fin r ↪o Fin (r + 2)) := ⟨c0⟩
  refine le_ciInf fun c => ?_
  have hcard : ((Finset.univ.map c.toEmbedding)ᶜ).card = 2 := by
    rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp hcard
  have hc : Set.range c = {i, j}ᶜ := by
    ext x
    have := Finset.ext_iff.mp he x
    simp only [Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at this
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, ← this, not_not]
    rfl
  rw [CenteredCodimTwoProof.minor_eq F t ht c hc]
  exact h i j hij

end CenteredCodimTwoProof
