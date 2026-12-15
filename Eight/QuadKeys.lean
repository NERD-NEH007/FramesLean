import Eight.QuadOrder

/-! An index for a quadruple uses only swaps and base eight packing.
Only the implication from equal keys to equal comparisons is required. -/
namespace Eight.Quad
noncomputable section
open Rebuild Masks

def first (t : Step) : Step :=
  if t.1 ≤ t.2.1 then t else (t.2.1,t.1,t.2.2)
def middle (t : Step) : Step :=
  if t.2.1 ≤ t.2.2.1 then t else (t.1,t.2.2.1,t.2.1,t.2.2.2)
def last (t : Step) : Step :=
  if t.2.2.1 ≤ t.2.2.2 then t else (t.1,t.2.1,t.2.2.2,t.2.2.1)
def order (t : Step) : Step := first (middle (last (first (middle (first t)))))
def pack (t : Step) := t.1.val + 8*(t.2.1.val + 8*(t.2.2.1.val + 8*t.2.2.2.val))
def key (t : Step) := pack (order t)

variable {P Q : Model} {t u : Step} {m : Mask}

theorem pack_inj (e : pack t = pack u) : t = u := by
  have part {i j : Site} {n k : ℕ} (h : i.val + 8*n = j.val + 8*k) : i = j ∧ n = k := by
    have e := congrArg (fun a => a % 8) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at e
    have f : i = j := Fin.ext e
    subst j
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) (Nat.add_left_cancel h)⟩
  obtain ⟨e₁,e₂⟩ := part e
  obtain ⟨e₃,e₄⟩ := part e₂
  obtain ⟨e₅,e₆⟩ := part e₄
  exact Prod.ext e₁ (Prod.ext e₃ (Prod.ext e₅ (Fin.ext e₆)))

theorem same_order (t : Step) : Same P Q (order t) ↔ Same P Q t := by
  have i (q : Step) : Same P Q (first q) ↔ Same P Q q := by
    unfold first
    split
    · rfl
    exact same₁
  have j (q : Step) : Same P Q (middle q) ↔ Same P Q q := by
    unfold middle
    split
    · rfl
    exact same₂
  have k (q : Step) : Same P Q (last q) ↔ Same P Q q := by
    unfold last
    split
    · rfl
    exact same₃
  simp only [order,i,j,k]

theorem same_key (e : key t = key u) : Same P Q t ↔ Same P Q u := by
  rw [← same_order,← same_order (P := P) (Q := Q) u,pack_inj e]

def insert (n : ℕ) (u : Step) := n ||| (2 ^ key u)
def Holds (P Q : Model) (root : Step) (n : ℕ) : Prop :=
  ∀ t, n.testBit (key t) = true → (Same P Q t ↔ Same P Q root)

theorem Holds.add {root : Step} {n : ℕ} (h : Holds P Q root n)
    (g : Same P Q u ↔ Same P Q root) : Holds P Q root (insert n u) := by
  intro t b
  simp only [insert,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at b
  rcases b with b|b
  · exact h _ b
  exact (same_key b.symm).trans g

theorem same_both (p : 0 < det P t * det P u) (q : 0 < det Q t * det Q u) :
    Same P Q t ↔ Same P Q u :=
  ⟨transfer p q,transfer ((mul_comm _ _).subst p) ((mul_comm _ _).subst q)⟩

theorem relative_of_same (p : Drawing P m) (q : Drawing Q m)
    (h : ∀ t u, StarAt m t → StarAt m u → (Same P Q t ↔ Same P Q u)) :
    Relative P Q m := by
  intro t u i j
  have ht := p.star_ne i
  have hu := p.star_ne j
  have jt := q.star_ne i
  have ju := q.star_ne j
  have e := h t u i j
  unfold Same at e
  rw [height_det,height_det,height_det,height_det,
    mul_mul_mul_comm,mul_mul_mul_comm (-4:ℝ) (det Q t) (-4:ℝ),
    mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < -4 * -4),
    mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < -4 * -4),
    le_iff_lt_or_eq,le_iff_lt_or_eq,or_iff_left (mul_ne_zero ht hu).symm,or_iff_left (mul_ne_zero jt ju).symm,
    compare ht hu,compare jt ju]
  rw [compare ht jt,compare hu ju] at e
  tauto

end
end Eight.Quad
