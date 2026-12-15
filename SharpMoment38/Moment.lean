module

public import SharpMoment38.Basic

/-!
# The second moment as a sum over ordered column triples

`6 · moment2 Φ = D4 (cols Φ)`.
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset

lemma qT_triple {n : ℕ} (Φ : Matrix (Fin 3) (Fin n) ℂ) {a b c : Fin n} (hab : a < b)
    (hbc : b < c) : qT Φ {a, b, c} = dd (cols Φ a) (cols Φ b) (cols Φ c) := by
  have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt hbc)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lt hab, ne_of_lt (hab.trans hbc)⟩
  have hf : (⇑(({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard) : Fin 3 → Fin n) =
      ![a, b, c] := by
    refine (Finset.orderEmbOfFin_unique hcard (fun x => ?_) ?_).symm
    · fin_cases x <;> simp
    · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      fin_cases i
      · exact hab
      · exact hbc
  unfold qT
  rw [dif_pos hcard, hf]
  simp [dd, detv, cols, Matrix.det_fin_three]
  ring_nf

lemma moment2_eq_sum_lt {n : ℕ} (Φ : Matrix (Fin 3) (Fin n) ℂ) :
    moment2 Φ = ∑ i, ∑ j, ∑ k,
      if i < j ∧ j < k then dd (cols Φ i) (cols Φ j) (cols Φ k) ^ 2 else 0 := by
  classical
  set S : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2) with hS
  have hR : (∑ i, ∑ j, ∑ k,
      if i < j ∧ j < k then dd (cols Φ i) (cols Φ j) (cols Φ k) ^ 2 else 0) =
      ∑ p ∈ S, dd (cols Φ p.1) (cols Φ p.2.1) (cols Φ p.2.2) ^ 2 := by
    rw [hS, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [hR, moment2]
  symm
  refine Finset.sum_bij (fun p _ => ({p.1, p.2.1, p.2.2} : Finset (Fin n))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt hp.2)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lt hp.1, ne_of_lt (hp.1.trans hp.2)⟩
  · intro p hp q hq hpq
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have hc : ∀ r : Fin n × Fin n × Fin n, r.1 < r.2.1 → r.2.1 < r.2.2 →
        ({r.1, r.2.1, r.2.2} : Finset (Fin n)).card = 3 := by
      intro r h1 h2
      rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt h2)]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne_of_lt h1, ne_of_lt (h1.trans h2)⟩
    have he : ∀ r : Fin n × Fin n × Fin n, ∀ (h1 : r.1 < r.2.1) (h2 : r.2.1 < r.2.2),
        (⇑(({r.1, r.2.1, r.2.2} : Finset (Fin n)).orderEmbOfFin (hc r h1 h2)) :
          Fin 3 → Fin n) = ![r.1, r.2.1, r.2.2] := by
      intro r h1 h2
      refine (Finset.orderEmbOfFin_unique (hc r h1 h2) (fun x => ?_) ?_).symm
      · fin_cases x <;> simp
      · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
        fin_cases i
        · exact h1
        · exact h2
    have e1 := he p hp.1 hp.2
    have e2 := he q hq.1 hq.2
    have hpq' : ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = {q.1, q.2.1, q.2.2} := hpq
    have key : ![p.1, p.2.1, p.2.2] = ![q.1, q.2.1, q.2.2] := by
      rw [← e1, ← e2]
      congr 1
      simp only [hpq']
    have k0 := congrFun key 0
    have k1 := congrFun key 1
    have k2 := congrFun key 2
    simp at k0 k1 k2
    exact Prod.ext k0 (Prod.ext k1 k2)
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    set e := T.orderEmbOfFin hT.2
    refine ⟨(e 0, e 1, e 2), ?_, ?_⟩
    · simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨e.strictMono (by decide), e.strictMono (by decide)⟩
    · have himg := Finset.image_orderEmbOfFin_univ T hT.2
      rw [← himg]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro (h | h | h) <;> exact ⟨_, h.symm⟩
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [e]
  · intro p hp
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [qT_triple Φ hp.1 hp.2]

theorem six_mul_moment2 {n : ℕ} (Φ : Matrix (Fin 3) (Fin n) ℂ) :
    6 * moment2 Φ = D4 (cols Φ) := by
  rw [moment2_eq_sum_lt, D4]
  symm
  exact sum_three_eq_six_mul (fun i j k => dd (cols Φ i) (cols Φ j) (cols Φ k) ^ 2)
    (fun i j k => by simp only [dd_swap12]) (fun i j k => by simp only [dd_swap23])
    (fun i k => by simp [dd_self12]) (fun i j => by simp [dd_self23])

end SharpMoment38
