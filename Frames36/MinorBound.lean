/-
Frames36.MinorBound: the 1/24 bound of the paper (bound form), proved as `minor_bound_proof`, whose type is the type of the pinned
`Frames36.minor_bound` (checked by `rfl` below). The Release module ties the two together.
For each column k with a nonzero entry, the 5 x 5 link matrix is singular (Basic.link_singular), so the five-point lemma bounds the
link sum by 24 m (over ordered pairs); the link sum is the sum of N G a b k over all a, b; summing over k gives 6 S G.
-/
import Frames36.FivePoint
import Frames36.Count

namespace Frames36

open Matrix

theorem N_rep13 (G : Matrix (Fin 3) (Fin 6) ℂ) (a b : Fin 6) : N G a b a = 0 := by
  rw [N_swap23 G a a b, N_rep12]

/-- The link sum over ordered pairs of the other five columns is the sum over all ordered pairs. -/
theorem link_sum (G : Matrix (Fin 3) (Fin 6) ℂ) (k : Fin 6) :
    ∑ i : Fin 5, ∑ j : Fin 5, N G (k.succAbove i) (k.succAbove j) k = ∑ a : Fin 6, ∑ b : Fin 6, N G a b k := by
  rw [Fin.sum_univ_succAbove _ k]
  have h0 : ∑ b : Fin 6, N G k b k = 0 := Finset.sum_eq_zero (fun b _ => N_rep13 G k b)
  rw [h0, zero_add]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fin.sum_univ_succAbove _ k, N_rep23, zero_add]

/-- `m ≤ N` on the increasing triples gives `m ≤ N` on every triple of distinct indices. -/
theorem ge_of_distinct (G : Matrix (Fin 3) (Fin 6) ℂ) (m : ℝ)
    (hm : ∀ t ∈ triples, m ≤ N G t.1 t.2.1 t.2.2) (a b c : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : m ≤ N G a b c := by
  have key : ∀ x y z : Fin 6, x < y → y < z → m ≤ N G x y z :=
    fun x y z h1 h2 => hm (x, y, z) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)
  have e1 := N_swap12 G a b c
  have e2 := N_swap23 G a b c
  have e3 := N_swap12 G a c b
  have e4 := N_swap23 G b a c
  have e5 := N_swap12 G b c a
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · linarith [key a b c h1 h3]
  · linarith [key a c b h2 h3]
  · exact absurd (lt_trans h1 h3) (not_lt.2 h2.le)
  · linarith [key c a b h2 h1]
  · linarith [key b a c h1 h2]
  · exact absurd (lt_trans h3 h1) (not_lt.2 h2.le)
  · linarith [key b c a h3 h2]
  · linarith [key c b a h3 h1]

/-- **The 1/24 bound** (bound form), the same type as `Frames36.minor_bound`. -/
theorem minor_bound_proof (G : Matrix (Fin 3) (Fin 6) ℂ) (m : ℝ)
    (hm : ∀ t ∈ triples, m ≤ N G t.1 t.2.1 t.2.2) : 24 * m ≤ S G := by
  rcases le_or_gt m 0 with hm0 | hm0
  · have : 0 ≤ S G := Finset.sum_nonneg (fun t _ => N_nonneg G _ _ _)
    linarith
  have hd := ge_of_distinct G m hm
  have hk : ∀ k : Fin 6, 24 * m ≤ ∑ a : Fin 6, ∑ b : Fin 6, N G a b k := by
    intro k
    have hcol : ∃ p, G p k ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      have h0 : N G (k.succAbove 0) (k.succAbove 1) k = 0 := by
        simp [N, minor_eq_det3, det3, h]
      have := hd (k.succAbove 0) (k.succAbove 1) k
        (Fin.succAbove_right_injective.ne (by decide)) (Fin.succAbove_ne k 0) (Fin.succAbove_ne k 1)
      linarith
    obtain ⟨p, hp⟩ := hcol
    rw [← link_sum]
    have L := five_point (Matrix.of fun i j : Fin 5 => N G (k.succAbove i) (k.succAbove j) k) m hm0
      (fun i j => by simp only [Matrix.of_apply]; exact N_swap12 G _ _ _)
      (fun i => by simp only [Matrix.of_apply]; exact N_rep12 G _ _)
      (fun i j hij => by
        simp only [Matrix.of_apply]
        exact hd _ _ _ (Fin.succAbove_right_injective.ne hij) (Fin.succAbove_ne k i) (Fin.succAbove_ne k j))
      (link_singular G k p hp)
    simpa only [Matrix.of_apply] using L
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 6))) => hk k)
  rw [sum_all] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  linarith

example : (type_of% @minor_bound_proof) = (type_of% @minor_bound) := rfl

end Frames36
