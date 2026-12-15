import Eight.Completion

/-! A closed walk reversing a determinant orientation cannot occur.
Each comparator changes the sign bit exactly when it exchanges two positions. -/
namespace Eight.Census
open Masks Quad Rebuild

abbrev Flag := Step × Bool

def one : Flag → Flag
  | ((i,j,k,l),s) => if i ≤ j then ((i,j,k,l),s) else ((j,i,k,l),!s)
def two : Flag → Flag
  | ((i,j,k,l),s) => if j ≤ k then ((i,j,k,l),s) else ((i,k,j,l),!s)
def three : Flag → Flag
  | ((i,j,k,l),s) => if k ≤ l then ((i,j,k,l),s) else ((i,j,l,k),!s)

def sortFlag (t : Flag) := one (two (three (one (two (one t)))))

noncomputable def value (P : Model) (t : Flag) :=
  if t.2 then -det P t.1 else det P t.1

theorem sort_value (P : Model) (t : Flag) : value P (sortFlag t) = value P t := by
  have a (u : Flag) : value P (one u) = value P u := by
    obtain ⟨⟨i,j,k,l⟩,s⟩ := u
    rw [one]
    split
    · rfl
    cases s <;> simp [value,det,swap₁ (pt P i) (pt P j)]
  have b (u : Flag) : value P (two u) = value P u := by
    obtain ⟨⟨i,j,k,l⟩,s⟩ := u
    rw [two]
    split
    · rfl
    cases s <;> simp [value,det,swap₂ (pt P i) (pt P j) (pt P k)]
  have c (u : Flag) : value P (three u) = value P u := by
    obtain ⟨⟨i,j,k,l⟩,s⟩ := u
    rw [three]
    split
    · rfl
    cases s <;> simp [value,det,swap₃ (pt P i) (pt P j) (pt P k) (pt P l)]
  simp only [sortFlag,a,b,c]

abbrev Hop := Quad.Link × Bool
def trail (m : Mask) (goal t : Flag) (ws : List Hop) : Bool :=
  ws.foldr (fun a next r => legal m a.1 && (sortFlag r == sortFlag (src a.1,a.2)) &&
    next (dst a.1,a.2)) (fun r => sortFlag r == sortFlag goal) t

def conflict (m : Mask) (w : Quad.Link) (ws : List Hop) :=
  legal m w && trail m (src w,true) (dst w,false) ws

variable {m : Mask} {P : Model} {t goal : Flag} {w : Quad.Link} {ws : List Hop}

theorem along (h : Drawing P m) (ok : trail m goal t ws = true)
    {y : ℝ} (pos : 0 < y * value P t) : 0 < y * value P goal := by
  induction ws generalizing t with
  | nil =>
    rw [trail,List.foldr_nil] at ok
    rwa [← sort_value,← eq_of_beq ok,sort_value]
  | cons v vs ih =>
    obtain ⟨a,s⟩ := v
    rw [trail,List.foldr_cons] at ok
    rw [Bool.and_eq_true,Bool.and_eq_true] at ok
    rw [← sort_value,eq_of_beq ok.1.2,sort_value] at pos
    have e : 0 < value P (src a,s) * value P (dst a,s) := by
      cases s <;> simpa [value] using legal_pos h a ok.1.1
    apply ih ok.2
    have g := mul_pos pos e
    rw [show y * value P (src a,s) * (value P (src a,s) * value P (dst a,s)) =
        y * value P (dst a,s) * value P (src a,s)^2 by ring] at g
    exact pos_of_mul_pos_left g (sq_nonneg _)

theorem impossible (s : Drawing P m) (ok : conflict m w ws = true) : False := by
  obtain ⟨hw,r⟩ := (Bool.and_eq_true _ _).mp ok
  have bad := along s r (y := det P (src w)) (legal_pos s w hw)
  change 0 < det P (src w) * -det P (src w) at bad
  rw [mul_neg,← sq] at bad
  exact (neg_nonpos.mpr (sq_nonneg _)).not_gt bad

end Eight.Census
