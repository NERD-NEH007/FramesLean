module

public import SharpMoment38.Tensor

/-!
# Identities for a weighted tight family of unit vectors
-/

@[expose] public section

namespace SharpMoment38

open Matrix Finset ComplexConjugate

variable {n : ℕ} {w : Fin n → ℝ} {u : Fin n → Fin 3 → ℂ}

lemma frame_quad (hT : WTight w u) (Q : Fin 3 → Fin 3 → ℂ) :
    ∑ i, (w i : ℂ) * ∑ a, ∑ c, Q a c * u i a * conj (u i c) = ∑ a, Q a a := by
  have : ∑ i, (w i : ℂ) * ∑ a, ∑ c, Q a c * u i a * conj (u i c) =
      ∑ a, ∑ c, Q a c * ∑ i, (w i : ℂ) * u i a * conj (u i c) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [this]
  have hT' : ∀ a c, ∑ i, (w i : ℂ) * u i a * conj (u i c) = if a = c then 1 else 0 := hT
  simp [hT']

lemma hh_ofReal (a b : Fin 3 → ℂ) :
    (hh a b : ℂ) = ∑ r, ∑ s, (conj (a r) * a s) * b r * conj (b s) := by
  rw [hh, ← Complex.mul_conj, ip, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [map_mul, Complex.conj_conj]
  ring

lemma sum_w_hh (hT : WTight w u) (a : Fin 3 → ℂ) :
    ∑ j, w j * hh a (u j) = nsq a := by
  apply Complex.ofReal_injective
  push_cast
  have h := frame_quad hT (fun r s => conj (a r) * a s)
  have e : ∑ r, a r * conj (a r) = ∑ r, conj (a r) * a r :=
    Finset.sum_congr rfl fun r _ => mul_comm _ _
  rw [nsq_ofReal, e, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hh_ofReal]

lemma sum_w (hT : WTight w u) (hu : ∀ i, nsq (u i) = 1) : ∑ i, w i = 3 := by
  apply Complex.ofReal_injective
  push_cast
  have e : ∀ i, (w i : ℂ) * ∑ a, ∑ c, (if a = c then (1 : ℂ) else 0) * u i a * conj (u i c) =
      w i := by
    intro i
    have h1 := nsq_ofReal (u i)
    rw [hu i, Complex.ofReal_one] at h1
    simp [ite_mul, ← h1]
  have h := frame_quad hT (fun r s => if r = s then (1 : ℂ) else 0)
  calc ∑ i, (w i : ℂ) = ∑ i, (w i : ℂ) * ∑ a, ∑ c,
        (if a = c then (1 : ℂ) else 0) * u i a * conj (u i c) :=
        Finset.sum_congr rfl fun i _ => (e i).symm
    _ = 3 := by rw [h]; simp

/-- Coefficients of `x ↦ det(a, b, x)`. -/
def crs (a b : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![a 1 * b 2 - b 1 * a 2, b 0 * a 2 - a 0 * b 2, a 0 * b 1 - b 0 * a 1]

lemma detv_eq_crs (a b x : Fin 3 → ℂ) : detv a b x = ∑ m, crs a b m * x m := by
  simp [detv, crs, Fin.sum_univ_three]; ring

lemma lagrange (hT : WTight w u) (a b : Fin 3 → ℂ) :
    ∑ k, w k * dd a b (u k) = nsq a * nsq b - hh a b := by
  apply Complex.ofReal_injective
  push_cast
  have h := frame_quad hT (fun r s => crs a b r * conj (crs a b s))
  have hl : ∑ k, (w k : ℂ) * (dd a b (u k) : ℂ) =
      ∑ i, (w i : ℂ) * ∑ r, ∑ s, crs a b r * conj (crs a b s) * u i r * conj (u i s) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [dd, ← Complex.mul_conj, detv_eq_crs, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [map_mul]
    ring
  rw [hl, h, nsq_ofReal, nsq_ofReal, hh_ofReal]
  simp only [crs, Fin.sum_univ_three, map_sub, map_mul]
  simp
  ring

lemma hh_le (hw : ∀ i, 0 ≤ w i) (hT : WTight w u) (a b : Fin 3 → ℂ) :
    hh a b ≤ nsq a * nsq b := by
  have h := lagrange hT a b
  have : 0 ≤ ∑ k, w k * dd a b (u k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (dd_nonneg _ _ _)
  linarith

lemma hh_self (a : Fin 3 → ℂ) : hh a a = nsq a ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  rw [hh_ofReal, nsq_ofReal]
  simp only [Fin.sum_univ_three]
  ring

lemma hh_nonneg (a b : Fin 3 → ℂ) : 0 ≤ hh a b := Complex.normSq_nonneg _

lemma w_le_one (hw : ∀ i, 0 ≤ w i) (hT : WTight w u) (hu : ∀ i, nsq (u i) = 1) (i : Fin n) :
    w i ≤ 1 := by
  have h := sum_w_hh hT (u i)
  rw [hu i] at h
  have hsingle : w i * hh (u i) (u i) ≤ ∑ j, w j * hh (u i) (u j) :=
    Finset.single_le_sum (f := fun j => w j * hh (u i) (u j))
      (fun j _ => mul_nonneg (hw j) (hh_nonneg _ _)) (Finset.mem_univ i)
  rw [hh_self, hu i] at hsingle
  linarith

lemma ee_le_one (hw : ∀ i, 0 ≤ w i) (hT : WTight w u) (hu : ∀ i, nsq (u i) = 1) (i : Fin n) :
    ee w u i ≤ 1 := by
  have h := sum_w_hh hT (u i)
  rw [hu i] at h
  rw [ee, ← h]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := hh_le hw hT (u i) (u j)
  rw [hu i, hu j, one_mul] at h1
  have h0 := hh_nonneg (u i) (u j)
  exact mul_le_mul_of_nonneg_left (by nlinarith) (hw j)

lemma ee_ge_third (hw : ∀ i, 0 ≤ w i) (hT : WTight w u) (hu : ∀ i, nsq (u i) = 1)
    (i : Fin n) : 1 / 3 ≤ ee w u i := by
  have h := sum_w_hh hT (u i)
  rw [hu i] at h
  have hw3 := sum_w hT hu
  have hsq : 0 ≤ ∑ j, w j * (hh (u i) (u j) - 1 / 3) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  have e : ∑ j, w j * (hh (u i) (u j) - 1 / 3) ^ 2 =
      ee w u i - 2 / 3 * ∑ j, w j * hh (u i) (u j) + 1 / 9 * ∑ j, w j := by
    unfold ee
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e, h, hw3] at hsq
  linarith

end SharpMoment38
