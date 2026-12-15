import Eight.Range

/-! Every test is on naturals. Negative differences are handled by testing
the two possible signs separately, with real-valued soundness below. -/
namespace Eight.Checker

structure Span where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Span.Has (s : Span) (x : ℝ) :=
  (s.a : ℝ) - s.b ≤ x ∧ x ≤ (s.c : ℝ) - s.d

def Span.posBand (s : Span) : Band := ⟨s.a-s.b,s.c-s.d⟩
def Span.flip (s : Span) : Span := ⟨s.d,s.c,s.b,s.a⟩
def Span.less (s : Span) (r : Band) : Span := ⟨s.a,s.b+r.hi,s.c,s.d+r.lo⟩

theorem Span.Has.flip {s : Span} {x : ℝ} (p : s.Has x) : s.flip.Has (-x) := by
  simp only [Span.Has,Span.flip]
  constructor <;> linarith only [p.1,p.2]

theorem Span.Has.less {s : Span} {r : Band} {x y : ℝ} (p : s.Has x) (q : r.Has y) :
    (s.less r).Has (x-y) := by
  simp only [Span.Has,Span.less,Nat.cast_add]
  constructor <;> linarith only [p.1,p.2,q.1,q.2]

theorem Span.Has.positive {s : Span} {x : ℝ} (p : s.Has x) (nn : 0 ≤ x) :
    s.posBand.Has x := by
  have le : s.d ≤ s.c := by exact_mod_cast (sub_nonneg.mp (nn.trans p.2))
  simp only [Span.posBand,Band.Has,Nat.cast_sub le]
  refine ⟨?_,p.2⟩
  rcases le_total s.a s.b with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact nn
  rw [Nat.cast_sub h]
  exact p.1

def range (a b : Cell) : Span :=
  ⟨pos a b, neg a b + err a b, pos a b + err a b, neg a b⟩

theorem range_ok {a b : Cell} {u v : Point} (p : a.Has u) (q : b.Has v) :
    (range a b).Has (4*bil u v) := by
  obtain ⟨l,r⟩ := abs_le.mp (centered p q)
  simp only [range,Span.Has,Nat.cast_add]
  constructor <;> linarith only [l,r]

def rejects (s : Span) (t : Band) : Bool :=
  s.c < s.d || (s.c-s.d)*(s.c-s.d) < t.lo || t.hi < (s.a-s.b)*(s.a-s.b)

theorem rejects_no {s : Span} {t : Band} {x : ℝ} (h : s.Has x) (k : t.Has (x*x))
    (r : rejects s t = true) : ¬ 0 ≤ x := by
  intro n
  have p := h.positive n
  have q := p.mul p
  have a : s.d ≤ s.c := by exact_mod_cast (sub_nonneg.mp (n.trans h.2))
  have b : t.lo ≤ (s.c-s.d)*(s.c-s.d) := by
    have z : (t.lo:ℝ) ≤ ((s.posBand.mul s.posBand).hi:ℝ) := k.1.trans q.2
    have w : t.lo ≤ (s.posBand.mul s.posBand).hi := by exact_mod_cast z
    exact w
  have c : (s.a-s.b)*(s.a-s.b) ≤ t.hi := by
    have z := q.1.trans k.2
    have w : (s.posBand.mul s.posBand).lo ≤ t.hi := by exact_mod_cast z
    exact w
  simp [rejects,not_lt.mpr a,not_lt.mpr b,not_lt.mpr c] at r

def impossible (xx yy xy : Span) (oriented : Bool) : Bool :=
  let t := xx.posBand.mul yy.posBand
  xx.c < xx.d || yy.c < yy.d || (rejects xy t && (oriented || rejects xy.flip t))

theorem impossible_no {xx yy xy : Span} {x y : ℝ} {oriented : Bool}
    (p : xx.Has (x*x)) (q : yy.Has (y*y)) (h : xy.Has (x*y))
    (sign : oriented = true → 0 < x*y) (r : impossible xx yy xy oriented = true) : False := by
  have u : xx.d ≤ xx.c := by
    exact_mod_cast (sub_nonneg.mp ((mul_self_nonneg x).trans p.2))
  have v : yy.d ≤ yy.c := by
    exact_mod_cast (sub_nonneg.mp ((mul_self_nonneg y).trans q.2))
  have t := (p.positive (mul_self_nonneg x)).mul (q.positive (mul_self_nonneg y))
  rw [mul_mul_mul_comm] at t
  simp only [impossible,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at r
  rcases r with (r|r)|⟨l,g⟩
  · exact u.not_gt r
  · exact v.not_gt r
  have n := rejects_no h t l
  rcases g with g|g
  · exact n (sign g).le
  exact rejects_no h.flip (by rw [neg_mul_neg]; exact t) g (neg_nonneg.mpr (lt_of_not_ge n).le)

end Eight.Checker
