module

public import SharpMoment38.Balance

/-!
# The weighted core quantities and the determinant cubic `T`

For weights `w` and vectors `u` we use
* `Ycore w u = ∑_{i,j,k} wᵢ wⱼ wₖ |det(uᵢ, uⱼ, uₖ)|⁴`,
* `hh a b = |⟨a, b⟩|²`, `ee w u i = ∑ⱼ wⱼ hh(uᵢ,uⱼ)²`, `EE w u = ∑ᵢ wᵢ eeᵢ`,
* the tensor `F_{ab,cd} = ∑ᵢ wᵢ u_{ia} u_{ib} conj(u_{ic}) conj(u_{id})`,
* the trilinear form `Tt A B C = ∑ ε ε ε ε A B C` over four permutations,

and prove `Ycore = Tt F F F` and `EE = ∑ |F|²`.
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset ComplexConjugate

/-- Inner product `⟨a, b⟩ = ∑ conj(a) b`. -/
def ip (a b : Fin 3 → ℂ) : ℂ := ∑ r, conj (a r) * b r

/-- `|⟨a, b⟩|²`. -/
noncomputable def hh (a b : Fin 3 → ℂ) : ℝ := Complex.normSq (ip a b)

/-- The weighted tightness condition `∑ᵢ wᵢ uᵢ uᵢ* = I`. -/
def WTight {n : ℕ} (w : Fin n → ℝ) (u : Fin n → Fin 3 → ℂ) : Prop :=
  ∀ a c, ∑ i, (w i : ℂ) * u i a * conj (u i c) = if a = c then 1 else 0

noncomputable def Ycore {n : ℕ} (w : Fin n → ℝ) (u : Fin n → Fin 3 → ℂ) : ℝ :=
  ∑ i, ∑ j, ∑ k, w i * w j * w k * dd (u i) (u j) (u k) ^ 2

noncomputable def ee {n : ℕ} (w : Fin n → ℝ) (u : Fin n → Fin 3 → ℂ) (i : Fin n) : ℝ :=
  ∑ j, w j * hh (u i) (u j) ^ 2

noncomputable def EE {n : ℕ} (w : Fin n → ℝ) (u : Fin n → Fin 3 → ℂ) : ℝ :=
  ∑ i, w i * ee w u i

abbrev Tens := Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ

/-- The six permutations of `Fin 3`. -/
def pm : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

/-- Their signs. -/
def sg : Fin 6 → ℂ := ![1, -1, -1, 1, 1, -1]

/-- The determinant cubic. -/
def Tt (A B C : Tens) : ℂ :=
  ∑ σ, ∑ τ, ∑ ρ, ∑ π, sg σ * sg τ * sg ρ * sg π *
    A (pm σ 0) (pm τ 0) (pm ρ 0) (pm π 0) * B (pm σ 1) (pm τ 1) (pm ρ 1) (pm π 1) *
      C (pm σ 2) (pm τ 2) (pm ρ 2) (pm π 2)

/-- The fourth-order frame tensor. -/
noncomputable def Ften {n : ℕ} (w : Fin n → ℝ) (u : Fin n → Fin 3 → ℂ) : Tens :=
  fun a b c d => ∑ i, (w i : ℂ) * u i a * u i b * conj (u i c) * conj (u i d)

lemma detv_eq_perm (a b c : Fin 3 → ℂ) :
    detv a b c = ∑ σ, sg σ * a (pm σ 0) * b (pm σ 1) * c (pm σ 2) := by
  simp [Fin.sum_univ_succ, pm, sg, detv]
  ring

lemma triple_prod {ι : Type*} [Fintype ι] (c : ℂ) (f g h : ι → ℂ) :
    c * (∑ i, f i) * (∑ j, g j) * (∑ k, h k) = ∑ i, ∑ j, ∑ k, c * f i * g j * h k := by
  rw [Finset.mul_sum Finset.univ f c, Finset.sum_mul Finset.univ (fun i => c * f i),
    Finset.sum_mul Finset.univ (fun i => c * f i * ∑ j, g j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum Finset.univ g (c * f i), Finset.sum_mul Finset.univ (fun j => c * f i * g j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum Finset.univ h (c * f i * g j)]

lemma quad_prod {ι : Type*} [Fintype ι] (f g h l : ι → ℂ) :
    (∑ i, f i) * (∑ j, g j) * (∑ k, h k) * (∑ m, l m) =
      ∑ i, ∑ j, ∑ k, ∑ m, f i * g j * h k * l m := by
  have e := triple_prod 1 f g h
  simp only [one_mul] at e
  rw [e, Finset.sum_mul Finset.univ _ (∑ m, l m)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul Finset.univ _ (∑ m, l m)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul Finset.univ _ (∑ m, l m)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum Finset.univ l]

lemma dd_sq_eq (a b c : Fin 3 → ℂ) :
    (dd a b c : ℂ) ^ 2 = ∑ σ, ∑ τ, ∑ ρ, ∑ π, sg σ * sg τ * sg ρ * sg π *
      ((a (pm σ 0) * a (pm τ 0) * conj (a (pm ρ 0)) * conj (a (pm π 0))) *
       (b (pm σ 1) * b (pm τ 1) * conj (b (pm ρ 1)) * conj (b (pm π 1))) *
       (c (pm σ 2) * c (pm τ 2) * conj (c (pm ρ 2)) * conj (c (pm π 2)))) := by
  have hsg : ∀ σ, conj (sg σ) = sg σ := by
    intro σ; fin_cases σ <;> simp [sg]
  have h1 : (dd a b c : ℂ) ^ 2 =
      detv a b c * detv a b c * conj (detv a b c) * conj (detv a b c) := by
    rw [dd, ← Complex.mul_conj]
    ring
  rw [h1, detv_eq_perm]
  simp only [map_sum, map_mul, hsg]
  rw [quad_prod]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun π _ => ?_
  ring

lemma Ycore_eq_Tt {n : ℕ} (w : Fin n → ℝ) (u : Fin n → Fin 3 → ℂ) :
    ((Ycore w u : ℝ) : ℂ) = Tt (Ften w u) (Ften w u) (Ften w u) := by
  have swap : ∀ (f : Fin n → Fin n → Fin n → Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℂ),
      ∑ i, ∑ j, ∑ k, ∑ σ, ∑ τ, ∑ ρ, ∑ π, f i j k σ τ ρ π =
        ∑ σ, ∑ τ, ∑ ρ, ∑ π, ∑ i, ∑ j, ∑ k, f i j k σ τ ρ π := by
    intro f
    have e1 : ∑ i, ∑ j, ∑ k, ∑ σ, ∑ τ, ∑ ρ, ∑ π, f i j k σ τ ρ π =
        ∑ p : Fin n × Fin n × Fin n, ∑ q : Fin 6 × Fin 6 × Fin 6 × Fin 6,
          f p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2.1 q.2.2.2 := by
      simp only [Fintype.sum_prod_type]
    have e2 : ∑ σ, ∑ τ, ∑ ρ, ∑ π, ∑ i, ∑ j, ∑ k, f i j k σ τ ρ π =
        ∑ q : Fin 6 × Fin 6 × Fin 6 × Fin 6, ∑ p : Fin n × Fin n × Fin n,
          f p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2.1 q.2.2.2 := by
      simp only [Fintype.sum_prod_type]
    rw [e1, e2, Finset.sum_comm]
  have hL : ∀ i j k, (w i : ℂ) * w j * w k * (dd (u i) (u j) (u k) : ℂ) ^ 2 =
      ∑ σ, ∑ τ, ∑ ρ, ∑ π, sg σ * sg τ * sg ρ * sg π *
        ((w i : ℂ) * u i (pm σ 0) * u i (pm τ 0) * conj (u i (pm ρ 0)) * conj (u i (pm π 0))) *
        ((w j : ℂ) * u j (pm σ 1) * u j (pm τ 1) * conj (u j (pm ρ 1)) * conj (u j (pm π 1))) *
        ((w k : ℂ) * u k (pm σ 2) * u k (pm τ 2) * conj (u k (pm ρ 2)) * conj (u k (pm π 2))) := by
    intro i j k
    rw [dd_sq_eq]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ =>
      Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun π _ => ?_
    ring
  unfold Ycore Tt Ften
  push_cast
  simp only [hL]
  rw [swap]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun π _ => ?_
  rw [triple_prod]

end SharpMoment38
