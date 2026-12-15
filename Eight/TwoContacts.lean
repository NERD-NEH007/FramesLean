import Eight.Turn
import Eight.StressCut

/-! Second-order information requires exactly two contacts, including zero-weight ones. -/
namespace Eight
noncomputable section
open Finset Filter Matrix FramesCeiling CeilingProof
open scoped Topology

namespace Stationary
variable {X : Stationary} {i a b : Site}

structure TwoContacts (X : Stationary) (i a b : Site) : Prop where
  ia : X.d i a = 1
  ib : X.d i b = 1
  ab : a ≠ b
  only : ∀ k, X.d i k = 1 → k = a ∨ k = b

theorem TwoContacts.split (h : X.TwoContacts i a b) (g : Site → ℝ) :
    (∑ j, X.a i j*g j) = X.a i a*g a + X.a i b*g b := by
  rw [← sum_pair (f := fun j => X.a i j*g j) h.ab]
  symm
  apply sum_subset (subset_univ _)
  intro j _ hj
  have z : X.a i j = 0 := by
    by_contra ne
    exact hj (by simpa only [mem_insert,mem_singleton] using h.only j (X.contact _ _ ne))
  rw [z,zero_mul]

theorem TwoContacts.row (h : X.TwoContacts i a b) (x : Site) :
    X.delta i * X.d x i + X.a i a * X.d x a + X.a i b * X.d x b = X.r x := by
  have e := X.column_field x i
  dsimp only at e
  rw [h.split, X.ds i x,X.ds a x,X.ds b x,← add_assoc] at e
  exact e

theorem TwoContacts.load (h : X.TwoContacts i a b) :
    X.a i a + X.a i b = X.r i := by
  simpa only [mul_one,X.load] using (h.split (fun _ => 1)).symm

theorem TwoContacts.poles (h : X.TwoContacts i a b) :
    X.r a = X.delta i + X.a i b * X.d a b ∧ X.r b = X.delta i + X.a i a * X.d a b := by
  constructor
  · simpa only [X.ds a i,h.ia,X.diag,mul_one,mul_zero,add_zero] using (h.row a).symm
  · simpa only [X.ds b i,h.ib,X.diag,X.ds b a,mul_one,mul_zero,add_zero] using (h.row b).symm

theorem TwoContacts.identity (h : X.TwoContacts i a b) :
    X.r a + X.r b - X.d a b * X.r i = 2 * X.delta i := by
  rw [h.poles.1,h.poles.2,← h.load]
  ring

theorem TwoContacts.gap (h : X.TwoContacts i a b) (hd : 1 ≤ X.delta i)
    {k : Site} (ka : k ≠ a) (kb : k ≠ b) (ki : k ≠ i) :
    X.r i + X.d i k ≤ X.r k := by
  rw [← h.row k,← h.load,X.ds i k]
  linarith only [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ X.d k i by linarith [X.floor _ _ ki]),
    mul_nonneg (X.nn i a) (sub_nonneg.mpr (X.floor _ _ ka)),
    mul_nonneg (X.nn i b) (sub_nonneg.mpr (X.floor _ _ kb))]

end Stationary

theorem phase_minimum (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) {X : Stationary}
    (eq : ∀ i j, X.d i j * opt = readSq (colsOf F i) (colsOf F j))
    {i a b : Site} (h : X.TwoContacts i a b) : 1 ≤ X.delta i := by
  let f := colsOf F
  have hp := opt_pos
  have pos : 0 < readSq (f a) (f b) := (mul_pos
    (show 0 < X.d a b by linarith [X.floor _ _ h.ab]) hp).trans_eq (eq _ _)
  have ne : wedge (f a) (f b) ≠ 0 := by
    intro z
    simp [readSq,z] at pos
  have ha : readSq (f i) (f a) = opt := by rw [← show X.d i a * opt = _ from eq i a,h.ia,one_mul]
  have hb : readSq (f i) (f b) = opt := by rw [← show X.d i b * opt = _ from eq i b,h.ib,one_mul]
  have ev := turn_eventually f i a b ne ha hb (by
    intro k ki ka kb
    have lt : 1 < X.d i k := lt_of_le_of_ne (X.floor _ _ ki.symm)
      (fun e => (h.only k e.symm).elim ka kb)
    exact (lt_mul_of_one_lt_left hp lt).trans_eq (eq _ _))
  have ev' := (continuous_neg.continuousAt (x := (0 : ℝ))).eventually
    (show ∀ᶠ t in 𝓝 (-(0:ℝ)), ∀ k, k ≠ i → opt ≤ readSq (turn (f i) (f a) (f b) t) (f k)
      by simpa only [neg_zero] using ev)
  obtain ⟨t,⟨up,dn⟩,ht⟩ := ((ev.and ev').filter_mono nhdsWithin_le_nhds |>.and
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin)).exists
  let v := turn (f i) (f a) (f b)
  have uv : awayCost f i (f i) ≤ awayCost f i (v t) := replace_cost F hf hm i _ up
  have dv : awayCost f i (f i) ≤ awayCost f i (v (-t)) := replace_cost F hf hm i _ dn
  let c := 2*(1-(spinPhase t).re)*opt^2
  have cp : 0 < c := mul_pos (spin_small ht) (by positivity)
  have step (k : Site) :
      readSq (f a) (f b) * (readSq (v t) (f k) + readSq (v (-t)) (f k) - 2*readSq (f i) (f k)) =
      c * (X.d a k + X.d b k - X.d a b * X.d i k) := by
    rw [turn_pair _ _ _ _ _ ne,ha,hb]
    have q (x y) : X.d x y * opt = readSq (f x) (f y) := eq x y
    simp only [← q,c]
    ring
  have tot := sum_congr (s₁ := univ.erase i) rfl (fun k _ => step k)
  simp only [← mul_sum,sum_sub_distrib,sum_add_distrib] at tot
  have row (x : Site) : ∑ k ∈ univ.erase i, X.d x k = X.r x - X.d x i := by
    rw [← X.rows,← add_sum_erase _ _ (mem_univ i)]
    ring
  rw [row,row,row,X.diag,X.ds a i,X.ds b i,h.ia,h.ib] at tot
  have low : 0 ≤ readSq (f a) (f b) *
      (awayCost f i (v t) + awayCost f i (v (-t)) - 2*awayCost f i (f i)) :=
    mul_nonneg pos.le (by linarith only [uv,dv])
  unfold awayCost at low
  rw [tot] at low
  have q := nonneg_of_mul_nonneg_right low cp
  linarith only [q,h.identity]

end
end Eight
