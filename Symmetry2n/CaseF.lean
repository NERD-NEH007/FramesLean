/-
Section 4, Case F: both poles are occupied. Remove both poles and four nonpolar sites of the
largest nonpolar weight `A`; insert a triple at each pole. All readings stay `≥ m` and the
total weight drops below `2`, so `det H < 1`.
-/
module

public import Symmetry2n.CaseFRead

@[expose] public section

namespace Symmetry2n

open Matrix Finset Real

/-- Replace the values of `f` at the indices `e x` by `g x`. -/
noncomputable def replaceAt {ι α : Type*} {n : ℕ} (e : ι → Fin n) (f : Fin n → α) (g : ι → α)
    (i : Fin n) : α :=
  by classical exact if h : ∃ x, e x = i then g h.choose else f i

lemma replaceAt_e {ι α : Type*} {n : ℕ} {e : ι → Fin n} (he : Function.Injective e)
    (f : Fin n → α) (g : ι → α) (x : ι) : replaceAt e f g (e x) = g x := by
  have h : ∃ y, e y = e x := ⟨x, rfl⟩
  unfold replaceAt
  rw [dif_pos h, he h.choose_spec]

lemma replaceAt_not {ι α : Type*} {n : ℕ} {e : ι → Fin n} {f : Fin n → α} {g : ι → α}
    {i : Fin n} (h : ∀ x, e x ≠ i) : replaceAt e f g i = f i := by
  unfold replaceAt
  rw [dif_neg]; push_neg; exact h

lemma sum_replaceAt {ι : Type*} [Fintype ι] {n : ℕ} {e : ι → Fin n} (he : Function.Injective e)
    (f : Fin n → ℝ) (g : ι → ℝ) :
    ∑ i, replaceAt e f g i = ∑ i, f i + (∑ x, g x - ∑ x, f (e x)) := by
  classical
  set s := Finset.univ.image e
  have hs : ∀ i, i ∉ s → ∀ x, e x ≠ i := by
    intro i hi x hx; exact hi (by simp [s, ← hx])
  rw [← Finset.sum_add_sum_compl s (replaceAt e f g), ← Finset.sum_add_sum_compl s f]
  have h1 : ∑ i ∈ s, replaceAt e f g i = ∑ x, g x := by
    rw [Finset.sum_image (fun x _ y _ h => he h)]
    exact Finset.sum_congr rfl fun x _ => replaceAt_e he f g x
  have h2 : ∑ i ∈ s, f i = ∑ x, f (e x) := Finset.sum_image (fun x _ y _ h => he h)
  have h3 : ∑ i ∈ sᶜ, replaceAt e f g i = ∑ i ∈ sᶜ, f i :=
    Finset.sum_congr rfl fun i hi => replaceAt_not (hs i (Finset.mem_compl.1 hi))
  rw [h1, h2, h3]; ring

namespace Sec4Hyp

variable {n : ℕ} {a : Fin n → ℝ} {u : Fin n → V3} {m : ℝ} {ω : ℂ} {τ : Fin n → Fin n}

/-- **Case F.** Both poles occupied gives a contradiction. -/
theorem caseF (H : Sec4Hyp n a u m ω τ) {iN iS : Fin n} (hN : u iN 2 = 1) (hS : u iS 2 = -1) :
    False := by
  classical
  obtain ⟨j0, hj0, hmax⟩ := H.exists_max_nonpolar
  set A := a j0 with hAdef
  have hA : 0 < A := H.ha j0
  set j1 := τ j0
  set j2 := τ j1
  set j3 := τ j2
  obtain ⟨d01, d02, d03, d12, d13, d23⟩ := H.four_distinct hj0
  have hj1 : Nonpolar (u j1) := H.nonpolar_tau hj0
  have hj2 : Nonpolar (u j2) := H.nonpolar_tau hj1
  have hj3 : Nonpolar (u j3) := H.nonpolar_tau hj2
  have aj1 : a j1 = A := H.haτ j0
  have aj2 : a j2 = A := by rw [H.haτ, aj1]
  have aj3 : a j3 = A := by rw [H.haτ, aj2]
  have e1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have e2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  -- poles are not nonpolar
  have pN : ¬ Nonpolar (u iN) := by unfold Nonpolar; rw [hN]; norm_num
  have pS : ¬ Nonpolar (u iS) := by unfold Nonpolar; rw [hS]; norm_num
  have neq : ∀ {i j : Fin n}, Nonpolar (u i) → ¬ Nonpolar (u j) → i ≠ j := by
    intro i j hi hj h; exact hj (h ▸ hi)
  have dNS : iN ≠ iS := by intro h; rw [h, hS] at hN; norm_num at hN
  -- the six indices
  let e : Bool × Fin 3 → Fin n := fun x => if x.1 then ![iN, j0, j1] x.2 else ![iS, j2, j3] x.2
  have he : Function.Injective e := by
    have n0N := neq hj0 pN; have n1N := neq hj1 pN; have n2N := neq hj2 pN
    have n3N := neq hj3 pN; have n0S := neq hj0 pS; have n1S := neq hj1 pS
    have n2S := neq hj2 pS; have n3S := neq hj3 pS
    rintro ⟨b, t⟩ ⟨b', t'⟩ h
    cases b <;> cases b' <;> fin_cases t <;> fin_cases t' <;>
      simp [e] at h ⊢ <;>
      first
      | exact absurd h ‹_›
      | exact absurd h.symm ‹_›
  -- relative pole weights and the triples
  set pN' := a iN / A
  set pS' := a iS / A
  have hpN : 0 < pN' := div_pos (H.ha iN) hA
  have hpS : 0 < pS' := div_pos (H.ha iS) hA
  have haN : a iN = pN' * A := (div_mul_cancel₀ _ hA.ne').symm
  have haS : a iS = pS' * A := (div_mul_cancel₀ _ hA.ne').symm
  let bt : Bool → ℝ := fun b => if b then beta pN' else beta pS'
  let sg : Bool → ℝ := fun b => sig (bt b) m A
  let ep : Bool → ℝ := fun b => if b then 1 else -1
  have hep : ∀ b, ep b ^ 2 = 1 := by intro b; cases b <;> simp [ep]
  have hbt0 : ∀ b, 2 / 3 ≤ bt b := by intro b; cases b <;> simp [bt, beta_ge]
  have hbt1 : ∀ b, bt b ≤ 3 / 4 := by intro b; cases b <;> simp [bt, beta_le]
  -- `m / A² ≤ κ`
  have hHk : m / A ^ 2 ≤ kap := by
    have hb := H.neighbor hj0
    rw [← hAdef] at hb
    rw [div_le_iff₀ (by positivity)]
    have := kap_pos
    nlinarith [mul_nonneg (mul_nonneg this.le (sq_nonneg A)) (sq_nonneg (u j0 2))]
  have hm := H.hm
  -- radii
  have hsg2 : ∀ b, sg b ^ 2 = 4 / (3 * bt b ^ 2) * (m / A ^ 2) := by
    intro b; simp only [sg, sig]; rw [Real.sq_sqrt (by have := hbt0 b; positivity)]
  have hsg0 : ∀ b, 0 ≤ sg b := fun b => Real.sqrt_nonneg _
  have hsgq : ∀ b, sg b ^ 2 ≤ 1 / 4 := by
    intro b
    rw [hsg2]
    have hb := hbt0 b
    have h3 : 4 / (3 * bt b ^ 2) ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have := three_kap_le
    have h0 : 0 ≤ m / A ^ 2 := by positivity
    calc 4 / (3 * bt b ^ 2) * (m / A ^ 2) ≤ 3 * kap :=
          mul_le_mul h3 hHk h0 (by norm_num)
      _ ≤ 1 / 4 := this
  have hsg1 : ∀ b, sg b ≤ 1 := by intro b; nlinarith [hsgq b, hsg0 b]
  -- the new configuration
  let W : Bool × Fin 3 → ℝ := fun x => bt x.1 * A
  let Q : Bool × Fin 3 → V3 := fun x => tri (ep x.1) (sg x.1) x.2
  let c := replaceAt e a W
  let w := replaceAt e u Q
  have hc0 : ∀ i, 0 ≤ c i := by
    intro i
    by_cases h : ∃ x, e x = i
    · obtain ⟨x, rfl⟩ := h
      simp only [c, replaceAt_e he]; have := hbt0 x.1; simp only [W]; positivity
    · push_neg at h; simp only [c, replaceAt_not h]; exact (H.ha i).le
  have hw1 : ∀ i, UnitV (w i) := by
    intro i
    by_cases h : ∃ x, e x = i
    · obtain ⟨x, rfl⟩ := h
      simp only [w, replaceAt_e he, Q]
      exact tri_unit (hep _) (by linarith [hsgq x.1]) _
    · push_neg at h; simp only [w, replaceAt_not h]; exact H.hu i
  -- retained sites
  have retained : ∀ j, (∀ x, e x ≠ j) → Nonpolar (u j) ∧ a j ≤ A := by
    intro j hj
    have hjN : j ≠ iN := fun h => hj (true, 0) (by simp [e, h])
    have hjS : j ≠ iS := fun h => hj (false, 0) (by simp [e, h])
    have hnp : Nonpolar (u j) := by
      by_contra hc
      rcases not_nonpolar (H.hu j) hc with h | h
      · exact hjN (H.pole_unique e1 h hN)
      · exact hjS (H.pole_unique e2 h hS)
    exact ⟨hnp, hmax j hnp⟩
  -- pole data in the uniform form
  let pole : Bool → Fin n := fun b => if b then iN else iS
  let pp : Bool → ℝ := fun b => if b then pN' else pS'
  have hpp : ∀ b, 0 < pp b := by intro b; cases b <;> simp [pp, hpN, hpS]
  have hbt : ∀ b, bt b = beta (pp b) := by intro b; cases b <;> rfl
  have hpole2 : ∀ b, u (pole b) 2 = ep b := by intro b; cases b <;> simp [pole, ep, hN, hS]
  have hapole : ∀ b, a (pole b) = pp b * A := by
    intro b; cases b <;> simp [pole, pp, haN, haS]
  have hpole_ne : ∀ b j, (∀ x, e x ≠ j) → pole b ≠ j := by
    intro b j hj h; cases b
    · exact hj (false, 0) (by simp [e, pole] at h ⊢; exact h)
    · exact hj (true, 0) (by simp [e, pole] at h ⊢; exact h)
  -- new site against retained site
  have hnew_old : ∀ x j, (∀ y, e y ≠ j) → m ≤ rd c w (e x) j := by
    intro x j hj
    obtain ⟨hnp, haj⟩ := retained j hj
    have hajpos := H.ha j
    unfold rd
    simp only [c, w, replaceAt_e he, replaceAt_not hj, W, Q]
    -- the old reading against the pole and the neighbour bound
    have hold := H.hrd (pole x.1) j (hpole_ne x.1 j hj)
    unfold rd at hold
    rw [polar_dot (H.hu _) (hep x.1) (hpole2 x.1), hapole] at hold
    have hnb := H.neighbor hnp
    set Z := ep x.1 * u j 2
    have hZ2 : Z ^ 2 = u j 2 ^ 2 := by simp only [Z]; rw [mul_pow, hep]; ring
    have hz := coord2_sq_le (H.hu j)
    have hZ1 : -1 ≤ Z := by nlinarith
    have hZ1' : Z ≤ 1 := by nlinarith
    obtain ⟨hang, ht⟩ := angle_ok (hpp x.1) hA hajpos haj hm hZ1 hZ1' (by nlinarith)
      (by rw [hZ2]; exact hnb)
    rw [← hbt] at hang ht
    have := tri_retained (β := bt x.1) (A := A) (a := a j) (m := m) (σ := sg x.1) x.2 (H.hu j)
      (hep x.1) (hsg0 _) (hsg1 _) (by linarith [hbt0 x.1]) hA hajpos hm.le ht hang
    linarith
  -- two new sites
  have hnew_new : ∀ x y, x ≠ y → m ≤ rd c w (e x) (e y) := by
    intro x y hxy
    unfold rd
    simp only [c, w, replaceAt_e he, W, Q]
    by_cases hb : x.1 = y.1
    · have ht : x.2 ≠ y.2 := fun h => hxy (Prod.ext hb h)
      rw [← hb, tri_dot_same (hep _) (by linarith [hsgq x.1]) ht]
      have hs := hsg2 x.1
      have hb0 : 0 < bt x.1 := by linarith [hbt0 x.1]
      have : bt x.1 * A * (bt x.1 * A) * (1 - (1 - 3 * sg x.1 ^ 2 / 2)) / 2 = m := by
        rw [show bt x.1 * A * (bt x.1 * A) * (1 - (1 - 3 * sg x.1 ^ 2 / 2)) / 2 =
          3 / 4 * (bt x.1 ^ 2 * A ^ 2) * sg x.1 ^ 2 by ring, hs]
        field_simp
      linarith
    · have key : ∀ b b' : Bool, b ≠ b' → ep b' = -ep b := by
        intro b b' h; cases b <;> cases b' <;> simp [ep] at h ⊢
      have hep' : ep y.1 = -ep x.1 := key x.1 y.1 hb
      rw [hep']
      have hd := tri_dot_opp (hep x.1) (hsg0 x.1) (hsg0 y.1) (hsgq x.1) (hsgq y.1) x.2 y.2
      have hbx := hbt0 x.1
      have hby := hbt0 y.1
      have hprod : 4 / 9 ≤ bt x.1 * bt y.1 := by nlinarith
      have hkap : m ≤ kap * A ^ 2 := by
        have := (div_le_iff₀ (by positivity : (0:ℝ) < A ^ 2)).1 hHk; linarith
      have hk := kap_le_quarter
      have hA2 : 0 < A ^ 2 := by positivity
      have h1 : 3 / 4 ≤ (1 - tri (ep x.1) (sg x.1) x.2 ⬝ᵥ tri (-ep x.1) (sg y.1) y.2) / 2 := by
        linarith
      have h2 : 0 ≤ bt x.1 * bt y.1 * A ^ 2 := by positivity
      calc m ≤ kap * A ^ 2 := hkap
        _ ≤ 4 / 9 * (3 / 4) * A ^ 2 := by nlinarith
        _ ≤ bt x.1 * bt y.1 * A ^ 2 * ((1 - tri (ep x.1) (sg x.1) x.2 ⬝ᵥ
              tri (-ep x.1) (sg y.1) y.2) / 2) := by nlinarith
        _ = bt x.1 * A * (bt y.1 * A) * (1 - tri (ep x.1) (sg x.1) x.2 ⬝ᵥ
              tri (-ep x.1) (sg y.1) y.2) / 2 := by ring
  have hall : ∀ i j, i ≠ j → m ≤ rd c w i j := by
    intro i j hij
    by_cases hi : ∃ x, e x = i
    · obtain ⟨x, rfl⟩ := hi
      by_cases hj : ∃ y, e y = j
      · obtain ⟨y, rfl⟩ := hj
        exact hnew_new x y (fun h => hij (h ▸ rfl))
      · push_neg at hj; exact hnew_old x j hj
    · push_neg at hi
      by_cases hj : ∃ y, e y = j
      · obtain ⟨y, rfl⟩ := hj
        rw [rd_symm]; exact hnew_old y i hi
      · push_neg at hj
        have : rd c w i j = rd a u i j := by
          unfold rd; simp only [c, w, replaceAt_not hi, replaceAt_not hj]
        rw [this]; exact H.hrd i j hij
  have hD := H.hopt c w hc0 hw1 hall
  -- the total weight drops
  have hsum : ∑ i, c i < 2 := by
    simp only [c]
    rw [sum_replaceAt he, H.hsum]
    have hW : ∑ x, W x = 3 * beta pN' * A + 3 * beta pS' * A := by
      simp only [W, bt, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three]; simp; ring
    have hE : ∑ x, a (e x) = a iN + 2 * A + (a iS + 2 * A) := by
      simp only [e, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three]
      simp [aj1, aj2, aj3, hAdef]; ring
    rw [hW, hE, haN, haS]
    have w1 := beta_weight hpN
    have w2 := beta_weight hpS
    nlinarith
  have hsum0 : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => hc0 i
  have := Dval_le c w
  nlinarith

end Sec4Hyp

end Symmetry2n
