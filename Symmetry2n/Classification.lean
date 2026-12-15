/-
A finite group of rotations of `ℝ³` all of whose elements have order `< 12` has at most `60`
elements. Proof by counting poles (Burnside's lemma): with `N = |H|` and stabilizer orders
`s_ω ∈ [2, 11]` over the `r` orbits of poles, `Σ_ω N/s_ω + 2(N - 1) = r N`, which forces
`r ≤ 3` and then `N ≤ 60` by a finite check.
-/
module

public import Symmetry2n.Group
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace Symmetry2n

open Matrix

local notation "O3" => orthogonalGroup (Fin 3) ℝ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### Arithmetic -/

/-- The finite check behind the icosahedral bound. -/
lemma triple_check : ∀ a ∈ Finset.Icc 2 11, ∀ b ∈ Finset.Icc 2 11, ∀ c ∈ Finset.Icc 2 11,
    a * b * c < a * b + b * c + c * a → 62 * (a * b * c) ≤ 60 * (a * b + b * c + c * a) := by
  decide

lemma burnside_arith {Ω : Type*} [Fintype Ω] (N : ℕ) (hN : 1 ≤ N) (s : Ω → ℕ)
    (hs2 : ∀ ω, 2 ≤ s ω) (hs11 : ∀ ω, s ω ≤ 11) (hdvd : ∀ ω, s ω ∣ N)
    (hsum : ∑ ω, N / s ω + 2 * N = Fintype.card Ω * N + 2) : N ≤ 60 := by
  classical
  set o : Ω → ℕ := fun ω => N / s ω with hodef
  have ho : ∀ ω, o ω * s ω = N := fun ω => Nat.div_mul_cancel (hdvd ω)
  have ho1 : ∀ ω, 1 ≤ o ω := by
    intro ω; by_contra h; push_neg at h
    have : o ω = 0 := by omega
    have := ho ω; rw [‹o ω = 0›, zero_mul] at this; omega
  have ho2 : ∀ ω, 2 * o ω ≤ N := by
    intro ω; rw [← ho ω]; have := hs2 ω; nlinarith
  set r := Fintype.card Ω with hr
  have hsum' : ∑ ω, o ω + 2 * N = r * N + 2 := hsum
  have h2o : 2 * ∑ ω, o ω ≤ r * N := by
    rw [Finset.mul_sum]
    calc ∑ ω, 2 * o ω ≤ ∑ _ω : Ω, N := Finset.sum_le_sum fun ω _ => ho2 ω
      _ = r * N := by simp [hr]
  have hro : r ≤ ∑ ω, o ω := by
    calc r = ∑ _ω : Ω, 1 := by simp [hr]
      _ ≤ ∑ ω, o ω := Finset.sum_le_sum fun ω _ => ho1 ω
  have hr4 : r < 4 := by
    by_contra h; push_neg at h
    have : 4 * N ≤ r * N := Nat.mul_le_mul_right N h
    omega
  -- one term against the rest
  have hone : ∀ ω, o ω + (r - 1) ≤ ∑ ω, o ω := by
    intro ω
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω)]
    have : r - 1 ≤ ∑ x ∈ Finset.univ.erase ω, o x := by
      calc r - 1 = ∑ _x ∈ Finset.univ.erase ω, 1 := by
            simp [Finset.card_erase_of_mem, hr]
        _ ≤ ∑ x ∈ Finset.univ.erase ω, o x := Finset.sum_le_sum fun x _ => ho1 x
    omega
  interval_cases hrv : r
  · omega
  · omega
  · -- two orbits: each has one point, so `N = s ≤ 11`
    have hne : Nonempty Ω := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨ω⟩ := hne
    have h1 := hone ω
    have : o ω = 1 := by have := ho1 ω; omega
    have := ho ω; rw [‹o ω = 1›, one_mul] at this
    have := hs11 ω; omega
  · -- three orbits
    have e : Ω ≃ Fin 3 := Fintype.equivFinOfCardEq (by omega)
    have hs3 : ∑ ω, o ω = ∑ i : Fin 3, o (e.symm i) :=
      (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm
    rw [hs3, Fin.sum_univ_three] at hsum'
    set a := s (e.symm 0)
    set b := s (e.symm 1)
    set c := s (e.symm 2)
    have h0 := ho (e.symm 0)
    have h1 := ho (e.symm 1)
    have h2 := ho (e.symm 2)
    have key := triple_check a (by simp [a, hs2, hs11]) b (by simp [b, hs2, hs11])
      c (by simp [c, hs2, hs11])
    -- `N (ab + bc + ca) = (N + 2) abc`
    have hz : (N : ℤ) * (a * b + b * c + c * a) = (N + 2) * (a * b * c) := by
      have e0 : ((o (e.symm 0) : ℤ)) * a = N := by exact_mod_cast h0
      have e1 : ((o (e.symm 1) : ℤ)) * b = N := by exact_mod_cast h1
      have e2 : ((o (e.symm 2) : ℤ)) * c = N := by exact_mod_cast h2
      have es : ((o (e.symm 0) : ℤ)) + o (e.symm 1) + o (e.symm 2) = N + 2 := by
        have : o (e.symm 0) + o (e.symm 1) + o (e.symm 2) = N + 2 := by omega
        exact_mod_cast this
      linear_combination -(b * c : ℤ) * e0 - (c * a : ℤ) * e1 - (a * b : ℤ) * e2 + (a * b * c : ℤ) * es
    have ha2 : (2 : ℤ) ≤ a := by exact_mod_cast hs2 _
    have hb2 : (2 : ℤ) ≤ b := by exact_mod_cast hs2 _
    have hc2 : (2 : ℤ) ≤ c := by exact_mod_cast hs2 _
    have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast hN
    have habc : (0 : ℤ) < a * b * c := by positivity
    have hlt : (a * b * c : ℤ) < a * b + b * c + c * a := by nlinarith
    have hltN : a * b * c < a * b + b * c + c * a := by exact_mod_cast hlt
    have hk : (62 * (a * b * c) : ℤ) ≤ 60 * (a * b + b * c + c * a) := by exact_mod_cast key hltN
    have hT : (0 : ℤ) < a * b + b * c + c * a - a * b * c := by linarith
    have : (N : ℤ) ≤ 60 := by
      by_contra hc; push_neg at hc
      nlinarith
    exact_mod_cast this

/-! ### Geometry of a nontrivial rotation -/

/-- A nontrivial rotation fixes exactly the two unit vectors `±p` on its axis. -/
lemma fixed_unit_pm {R : M3} (hR : Rᵀ * R = 1) (hdet : R.det = 1) (hne : R ≠ 1) {p v : V3}
    (hp : UnitV p) (hfp : R *ᵥ p = p) (hv : UnitV v) (hfv : R *ᵥ v = v) : v = p ∨ v = -p := by
  by_contra h
  push_neg at h
  have hpn : p ≠ -p := by
    intro h'
    have : p = 0 := by
      ext k; have := congrFun h' k; simp at this; simp; linarith
    rw [this] at hp; unfold UnitV at hp; simp at hp
  have hnp : UnitV (-p) := by unfold UnitV at hp ⊢; simpa using hp
  have hfnp : R *ᵥ (-p) = -p := by rw [mulVec_neg, hfp]
  exact hne (rot_fix_eq_one hR hdet hp hnp hv hpn (Ne.symm h.1) (Ne.symm h.2) hfp hfnp hfv)

/-! ### The pole set and the action -/

section Poles

variable (H : Subgroup O3)

/-- Poles: unit vectors fixed by a nontrivial element of `H`. -/
def poleSet : Set V3 :=
  {p | UnitV p ∧ ∃ g ∈ H, (g : M3) ≠ 1 ∧ (g : M3) *ᵥ p = p}

variable {H}

lemma unit_mulVec (g : O3) {p : V3} (hp : UnitV p) : UnitV ((g : M3) *ᵥ p) := by
  unfold UnitV
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, orth_transpose_mul, one_mulVec]
  exact hp

lemma smul_mem_poleSet {g : O3} (hg : g ∈ H) {p : V3} (hp : p ∈ poleSet H) :
    (g : M3) *ᵥ p ∈ poleSet H := by
  obtain ⟨hpu, h, hh, hne, hfix⟩ := hp
  refine ⟨unit_mulVec g hpu, g * h * g⁻¹, H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg), ?_, ?_⟩
  · intro h1
    apply hne
    have : g * h * g⁻¹ = 1 := Subtype.ext h1
    have : h = 1 := by
      have := congrArg (fun x => g⁻¹ * x * g) this; simpa [mul_assoc] using this
    rw [this]; rfl
  · calc ((g * h * g⁻¹ : O3) : M3) *ᵥ ((g : M3) *ᵥ p)
        = ((g * h * g⁻¹ * g : O3) : M3) *ᵥ p := mulVec_mulVec _ _ _
      _ = ((g * h : O3) : M3) *ᵥ p := by rw [inv_mul_cancel_right]
      _ = (g : M3) *ᵥ ((h : M3) *ᵥ p) := (mulVec_mulVec _ _ _).symm
      _ = (g : M3) *ᵥ p := by rw [hfix]

/-- `H` acts on its poles. -/
def poleSmul (g : H) (p : poleSet H) : poleSet H :=
  ⟨((g : O3) : M3) *ᵥ (p : V3), smul_mem_poleSet g.2 p.2⟩

instance poleAction : MulAction H (poleSet H) where
  smul := poleSmul
  one_smul p := Subtype.ext (one_mulVec (p : V3))
  mul_smul g h p := Subtype.ext (mulVec_mulVec (p : V3) _ _).symm

lemma poleAction_smul (g : H) (p : poleSet H) :
    ((g • p : poleSet H) : V3) = ((g : O3) : M3) *ᵥ (p : V3) := rfl

end Poles

section Count

variable {H : Subgroup O3} [hfin : Finite H] (hdet : ∀ A ∈ H, (A : M3).det = 1)
include hdet

lemma poleSet_finite : (poleSet H).Finite := by
  refine Set.Finite.subset (Set.finite_iUnion fun g : H =>
    (?_ : {p : V3 | UnitV p ∧ ((g : O3) : M3) ≠ 1 ∧ ((g : O3) : M3) *ᵥ p = p}.Finite)) ?_
  rotate_left
  · rintro p ⟨hp, g, hg, hne, hf⟩
    exact Set.mem_iUnion.2 ⟨⟨g, hg⟩, hp, hne, hf⟩
  by_cases h1 : ((g : O3) : M3) = 1
  · exact Set.Finite.subset Set.finite_empty (by rintro v ⟨-, h, -⟩; exact absurd h1 h)
  · obtain ⟨q, hq, hfq⟩ := exists_axis orth_transpose_mul (hdet g g.2)
    apply Set.Finite.subset (Set.toFinite ({q, -q} : Set V3))
    rintro v ⟨hv, -, hfv⟩
    rcases fixed_unit_pm orth_transpose_mul (hdet g g.2) h1 hq hfq hv hfv with h | h <;> simp [h]

/-- The fixed points of a nontrivial element are exactly two poles. -/
lemma ncard_fixedBy_ne_one {g : H} (hg : g ≠ 1) :
    Nat.card (MulAction.fixedBy (poleSet H) g) = 2 := by
  have h1 : ((g : O3) : M3) ≠ 1 := by
    intro h; apply hg; exact Subtype.ext (Subtype.ext h)
  obtain ⟨q, hq, hfq⟩ := exists_axis orth_transpose_mul (hdet g g.2)
  have hnq : UnitV (-q) := by unfold UnitV at hq ⊢; simpa using hq
  have hfnq : ((g : O3) : M3) *ᵥ (-q) = -q := by rw [mulVec_neg, hfq]
  have hqP : q ∈ poleSet H := ⟨hq, g, g.2, h1, hfq⟩
  have hnqP : -q ∈ poleSet H := ⟨hnq, g, g.2, h1, hfnq⟩
  have hqn : q ≠ -q := by
    intro h'
    have : q = 0 := by ext k; have := congrFun h' k; simp at this; simp; linarith
    rw [this] at hq; unfold UnitV at hq; simp at hq
  have hset : MulAction.fixedBy (poleSet H) g = {⟨q, hqP⟩, ⟨-q, hnqP⟩} := by
    ext ⟨v, hv⟩
    simp only [MulAction.mem_fixedBy, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
      poleAction_smul]
    constructor
    · intro hfv
      exact fixed_unit_pm orth_transpose_mul (hdet g g.2) h1 hq hfq hv.1 hfv
    · rintro (h | h) <;> rw [h]
      · exact hfq
      · exact hfnq
  rw [hset, Nat.card_coe_set_eq, Set.ncard_pair]
  intro h; apply hqn; exact congrArg Subtype.val h

/-- Stabilizers of poles are cyclic. -/
lemma stabilizer_cyclic (x : poleSet H) : IsCyclic (MulAction.stabilizer H x) := by
  classical
  set p : V3 := (x : V3)
  have hp : UnitV p := x.2.1
  -- for `g` in the stabilizer, `hh p * g * hh p = rotZ (φ g)`
  let M : MulAction.stabilizer H x → M3 := fun g => hh p * (((g : H) : O3) : M3) * hh p
  have hfixg : ∀ g : MulAction.stabilizer H x, (((g : H) : O3) : M3) *ᵥ p = p := by
    intro g
    have := g.2
    rw [MulAction.mem_stabilizer_iff] at this
    exact congrArg Subtype.val this
  have hM : ∀ g, ∃ z : ℂ, Complex.normSq z = 1 ∧ M g = rotZ z := fun g =>
    conj_eq_rotZ orth_transpose_mul (hdet _ (g : H).2) hp (hfixg g)
  let φ : MulAction.stabilizer H x → ℂ := fun g => ⟨M g 0 0, M g 1 0⟩
  have hφ : ∀ g, M g = rotZ (φ g) := by
    intro g
    obtain ⟨z, -, hz⟩ := hM g
    have : φ g = z := by
      apply Complex.ext <;> simp [φ, hz, rotZ]
    rw [this, hz]
  have hMmul : ∀ g h, M (g * h) = M g * M h := by
    intro g h
    simp only [M, Subgroup.coe_mul, UnitaryGroup.mul_val]
    have e : hh p * (((g : H) : O3) : M3) * hh p * (hh p * (((h : H) : O3) : M3) * hh p) =
        hh p * (((g : H) : O3) : M3) * (hh p * hh p) * (((h : H) : O3) : M3) * hh p := by
      simp only [Matrix.mul_assoc]
    rw [e, hh_mul_self, Matrix.mul_one, Matrix.mul_assoc (hh p) (((g : H) : O3) : M3)]
  let f : MulAction.stabilizer H x →* ℂ :=
    { toFun := φ
      map_one' := by
        have : M 1 = 1 := by simp [M, hh_mul_self]
        apply rotZ_injective
        rw [← hφ, this, rotZ_one]
      map_mul' := by
        intro g h
        apply rotZ_injective
        rw [← hφ, hMmul, hφ, hφ, rotZ_mul] }
  have hf : Function.Injective f := by
    intro g h hgh
    have hM' : M g = M h := by rw [hφ, hφ]; exact congrArg rotZ hgh
    have : (((g : H) : O3) : M3) = (((h : H) : O3) : M3) := by
      have := congrArg (fun X => hh p * X * hh p) hM'
      simp only [M, ← Matrix.mul_assoc, hh_mul_self, Matrix.one_mul] at this
      simpa [Matrix.mul_assoc, hh_mul_self] using this
    exact Subtype.ext (Subtype.ext (Subtype.ext this))
  haveI : Finite (MulAction.stabilizer H x) := inferInstance
  exact isCyclic_of_injective_ringHom f hf

variable (hord : ∀ A ∈ H, orderOf A < 12)
include hord

lemma card_stabilizer_le (x : poleSet H) : Nat.card (MulAction.stabilizer H x) ≤ 11 := by
  haveI := stabilizer_cyclic hdet x
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := MulAction.stabilizer H x)
  rw [← hγ]
  have h1 : orderOf γ = orderOf ((γ : H) : O3) := by
    rw [← orderOf_submonoid (H := (MulAction.stabilizer H x).toSubmonoid),
      ← orderOf_submonoid (H := H.toSubmonoid)]
  have := hord _ (γ : H).2
  omega

omit hord in
lemma two_le_card_stabilizer (x : poleSet H) : 2 ≤ Nat.card (MulAction.stabilizer H x) := by
  obtain ⟨-, g, hg, hne, hfix⟩ := x.2
  have hmem : (⟨g, hg⟩ : H) ∈ MulAction.stabilizer H x := by
    rw [MulAction.mem_stabilizer_iff]; exact Subtype.ext hfix
  have hne' : MulAction.stabilizer H x ≠ ⊥ := by
    intro h
    rw [h, Subgroup.mem_bot] at hmem
    apply hne
    have := congrArg (fun y : H => ((y : O3) : M3)) hmem
    simpa using this
  have := (Subgroup.one_lt_card_iff_ne_bot _).2 hne'
  omega

/-- **The order bound** for finite rotation groups with all orders `< 12`. -/
theorem card_le_sixty : Nat.card H ≤ 60 := by
  classical
  haveI : Fintype H := Fintype.ofFinite H
  haveI : Finite (poleSet H) := (poleSet_finite hdet).to_subtype
  haveI : Fintype (poleSet H) := Fintype.ofFinite _
  haveI : ∀ g : H, Fintype (MulAction.fixedBy (poleSet H) g) := fun g => Fintype.ofFinite _
  haveI : ∀ x : poleSet H, Fintype (MulAction.stabilizer H x) := fun x => Fintype.ofFinite _
  haveI : Fintype (Quotient (MulAction.orbitRel H (poleSet H))) := Fintype.ofFinite _
  set N := Nat.card H with hNdef
  have hN : 1 ≤ N := Nat.card_pos
  -- Burnside
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H (poleSet H)
  simp only [← Nat.card_eq_fintype_card] at hB
  have hsplit : ∑ g : H, Nat.card (MulAction.fixedBy (poleSet H) g) =
      Nat.card (poleSet H) + 2 * (N - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : H))]
    have h1 : Nat.card (MulAction.fixedBy (poleSet H) (1 : H)) = Nat.card (poleSet H) := by
      rw [show MulAction.fixedBy (poleSet H) (1 : H) = Set.univ by ext; simp]
      exact Nat.card_univ
    have h2 : ∑ g ∈ Finset.univ.erase (1 : H), Nat.card (MulAction.fixedBy (poleSet H) g) =
        2 * (N - 1) := by
      rw [Finset.sum_congr rfl fun g hg => ncard_fixedBy_ne_one hdet (Finset.ne_of_mem_erase hg)]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]
    rw [h1, h2]
  -- orbit decomposition
  have hP := MulAction.card_eq_sum_card_group_div_card_stabilizer H (poleSet H)
  simp only [← Nat.card_eq_fintype_card] at hP
  rw [← hNdef] at hP
  apply burnside_arith N hN
    (fun ω : Quotient (MulAction.orbitRel H (poleSet H)) => Nat.card (MulAction.stabilizer H ω.out))
    (fun ω => two_le_card_stabilizer hdet _) (fun ω => card_stabilizer_le hdet hord _)
    (fun ω => Subgroup.card_subgroup_dvd_card _)
  rw [Fintype.card_eq_nat_card]
  rw [← hNdef] at hB
  rw [hsplit, hP] at hB
  have : N - 1 + 1 = N := Nat.sub_add_cancel hN
  omega

end Count

end Symmetry2n
