import Eight.Budget

/-! Integer row counts sharpen the polynomial upper bound for arbitrary column weights. -/
namespace Eight
noncomputable section
open Finset TwoRow CeilingProof FramesCeiling Matrix

def cut : ℝ := 753/31250
def low (u : ℝ) := 19/11*u*u - 2*cut - 2/1000
def high (u : ℝ) := 19/11*(262/1000)*u - 2*cut + 2/1000

theorem interval_count {u v t x : ℝ}
    (hu : 238/1000 ≤ u) (hu' : u ≤ 262/1000) (hv : 238/1000 ≤ v) (hv' : v ≤ 262/1000)
    (hm : u ≤ v) (hx : 0 ≤ x) (he : x = u*v*(1-t) - 2*cut) :
    let e := 18*(x * (t+8/11)^2)
    (if 34/1000 ≤ x then low u else 0) ≤ x + e ∧
      x ≤ (if 34/1000 ≤ x then high u else 0) + e := by
  intro e
  have hlo : u*(238/1000) ≤ u*v := mul_le_mul_of_nonneg_left hv (by linarith)
  have hmin : u*u ≤ u*v := mul_le_mul_of_nonneg_left hm (by linarith)
  have hhi : u*v ≤ u*(262/1000) := mul_le_mul_of_nonneg_left hv' (by linarith)
  have hvv : u*v ≤ (262/1000 : ℝ)^2 := by linarith
  have hv0 : 0 < u*v := by linarith
  by_cases h : 34/1000 ≤ x
  · rw [if_pos h, if_pos h]
    have hpen : 18*(34/1000)*(t+8/11)^2 ≤ e := by
      unfold e
      nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (t+8/11))]
    have hsq : (u*v)^2 ≤ ((262/1000 : ℝ)^2)^2 := by nlinarith only [hvv,hv0]
    unfold low high
    constructor
    · linarith only [he, hmin, hpen, hsq, sq_nonneg ((153/125)*(t+8/11)-u*v)]
    · linarith only [he, hhi, hpen, hsq, sq_nonneg ((153/125)*(t+8/11)+u*v)]
  · rw [if_neg h, if_neg h, zero_add]
    have ht : 1/4 ≤ t+8/11 := by
      by_contra! hc
      unfold cut at he
      linarith only [he, h, hu, hlo, mul_lt_mul_of_pos_left hc hv0]
    constructor
    · exact add_nonneg hx (by unfold e; positivity)
    · have h2 : 1 ≤ 18*(t+8/11)^2 := by nlinarith
      unfold e
      linarith only [mul_le_mul_of_nonneg_left h2 hx]

variable {p : Fin 8 → Point} {w : Fin 8 → ℝ}

set_option maxHeartbeats 1200000 in
theorem constraints (g : Balanced p w) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i j, i ≠ j → 2*cut ≤ w i*w j*(1-dot (p i) (p j))) (i : Fin 8) :
    (238/1000 ≤ w i ∧ w i ≤ 262/1000) ∧
      ∑ j, penalty p w cut (quad (8/11)) i j ≤ 212/1000000 := by
  let R := ∑ j, penalty p w cut (quad (8/11)) i j
  have hn : 0 ≤ R := by
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg _ (sq_nonneg _)
    unfold gap
    split
    · exact le_rfl
    · exact sub_nonneg.mpr (hp i j (by assumption))
  have hb := budget (quad_bound (c := 8/11) (by norm_num)) g (by norm_num [cut]) hp i
  have hl := hb (1/20)
  have hh := hb (-1/20)
  have h := hb 0
  have h0 := hw i
  have h2 : w i ≤ 2 := (Finset.single_le_sum (s := univ) (f := w)
    (fun j _ => hw j) (mem_univ i)).trans_eq g.total
  unfold R at hn
  simp only [quad, cut, Nat.cast_ofNat] at hn hl hh h ⊢
  refine ⟨⟨?_,?_⟩,?_⟩
  · by_contra! e
    linarith only [hn,hl,e,mul_nonneg h0 (sub_nonneg.mpr e.le)]
  · by_contra! e
    linarith only [hn,hh,e,mul_nonneg (sub_nonneg.mpr e.le) (sub_nonneg.mpr h2)]
  · linarith only [h]

theorem impossible (g : Balanced p w) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i j, i ≠ j → 2*cut ≤ w i*w j*(1-dot (p i) (p j))) : False := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image univ w univ_nonempty
  let x := gap p w cut i
  let E := penalty p w cut (quad (8/11)) i
  let U := w i
  let k := (univ.filter (fun j => 34/1000 ≤ x j)).card
  obtain ⟨⟨hl,hh⟩,he⟩ := constraints g hw hp i
  have pair (j : Fin 8) :
      (if 34/1000 ≤ x j then low U else 0) ≤ x j + 18*E j ∧
      x j ≤ (if 34/1000 ≤ x j then high U else 0) + 18*E j := by
    by_cases hij : i = j
    · subst j
      norm_num [E, penalty, x, gap]
    have hj := (constraints g hw hp j).1
    have eq : x j = w i*w j*(1-dot (p i) (p j)) - 2*cut := if_neg hij
    exact interval_count hl hh hj.1 hj.2 (hi j (mem_univ j)) (eq.symm ▸ sub_nonneg.mpr (hp i j hij)) eq
  have lb := Finset.sum_le_sum (s := univ) fun j _ => (pair j).1
  have ub := Finset.sum_le_sum (s := univ) fun j _ => (pair j).2
  have hx : ∑ j, x j = 2*U - 14*cut := by
    unfold x U
    rw [gap_total g]
    push_cast
    ring
  have cnt (c : ℝ) : ∑ j, (if 34/1000 ≤ x j then c else 0) = (k:ℝ) * c := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp only [cnt, sum_add_distrib, ← Finset.mul_sum, hx] at lb ub
  change ∑ j, E j ≤ _ at he
  change (238:ℝ)/1000 ≤ U at hl
  rcases Nat.lt_or_ge k 3 with h|h
  · have h' : (k:ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
    have aux := mul_le_mul_of_nonneg_right h' (show 0 ≤ high U by unfold high cut; linarith)
    unfold high cut at ub aux
    linarith only [ub, he, aux, hl]
  · have h' : (3:ℝ) ≤ k := by exact_mod_cast h
    have aux := mul_le_mul_of_nonneg_right h' (show 0 ≤ low U by unfold low cut; nlinarith)
    unfold low cut at lb aux
    linarith only [lb, he, aux, hl, sq_nonneg (U - 238/1000)]

theorem frame_cut (F : Mat 2 8) (hf : F * Fᴴ = 1) :
    minDet F (by decide) < 753/31250 := by
  by_contra! h
  have hfloor : Floor F cut := fun c => h.trans (min_le F (by decide) c)
  choose p hl using fun i => sphere_of_column (F 0 i) (F 1 i)
  apply impossible (balance hl hf) (fun i => wt_nonneg _ _)
  intro i j hij
  rw [← (hl i).det (hl j)]
  exact mul_le_mul_of_nonneg_left ((floor_iff_pairs F cut).mp hfloor i j hij) (by norm_num)

theorem improved_upper : M ℂ 2 8 ≤ 753/31250 := by
  apply csSup_le (floors_nonempty ℂ 2 8 (by decide))
  rintro t ⟨F,hF,hf⟩
  exact (le_min F (by decide) t hf).trans (frame_cut F hF).le

end
end Eight
