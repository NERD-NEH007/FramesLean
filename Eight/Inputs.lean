import Eight.AnyCenter

/-! A reading plan checks only explicit indices. Every input pair must
be strictly ordered, distinct from other inputs, and a noncontact. -/
namespace Eight.Pivot
open Masks Rebuild Quad

abbrev Inputs := List (Site × Site)
abbrev Record := Row × Inputs × List Site × Step × List (Step × Step)

def known (m : Mask) (K : Inputs) (x y : Site) :=
  x == y || edge m x y || K.contains (x,y) || K.contains (y,x)

def step (m : Mask) (K : Inputs) (L : List Site) (t v : Step) :=
  decide (sep t.2 ∧ seen L t.2) && (key t == key v) &&
  usable m Quad.sites v && known m K t.1 t.2.1 && known m K t.1 t.2.2.1 && known m K t.1 t.2.2.2

def follow (m : Mask) (K : Inputs) (L : List Site) (R : List (Step × Step)) : Bool :=
  R.foldr (fun t next S => step m K S t.1 t.2 && next (t.1.1 :: S))
    (fun S => decide (∀ i : Site, i ∈ S)) L

def setup (m : Mask) (K : Inputs) (L : List Site) (u : Step) :=
  decide (u.1 ∈ L) && usable m L u && L.all (fun i => L.all (known m K i))

def clean (m : Mask) (K : Inputs) : Bool :=
  decide K.Nodup && K.all (fun z => decide (z.1 < z.2) && !edge m z.1 z.2)

def excess (e : Row) : ℕ := if [22,23,24,37].contains e.1 then 1 else 0

def verify : Record → Bool
  | (e,K,L,u,R) =>
    clean e.2 K && decide (Checker.degreeSum e + 2*K.length = 36 + 2 * excess e) &&
    setup e.2 K L u && follow e.2 K L R

variable {P Q : Model} {K : Inputs} {e : Row} {L : List Site} {u : Step}

def EqualOn (P Q : Model) (K : Inputs) :=
  ∀ z ∈ K, P.d z.1 z.2 = Q.d z.1 z.2

theorem read (p : Drawing P e.2) (q : Drawing Q e.2) (h : EqualOn P Q K)
    {x y : Site} (ok : known e.2 K x y = true) : P.d x y = Q.d x y := by
  simp only [known,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
  rcases ok with ((rfl|t)|a)|b
  · rw [P.self,Q.self]
  · exact ((p.read _ _).mp t).trans ((q.read _ _).mp t).symm
  · exact h _ a
  rw [P.symm,Q.symm]
  exact h _ b

theorem proceed (he : e ∈ Rim.pending) (p : Drawing P e.2) (q : Drawing Q e.2)
    (h : EqualOn P Q K) (hu : StarAt e.2 u) (ins : Inside L u) (g : Agree P Q L)
    (R : List (Step × Step)) (ok : follow e.2 K L R = true) : ∀ i j, P.d i j = Q.d i j := by
  induction R generalizing L with
  | nil =>
    have all : ∀ i : Site, i ∈ L := of_decide_eq_true ok
    exact fun i j => g _ (all i) _ (all j)
  | cons a r ih =>
    obtain ⟨t,v⟩ := a
    change (step e.2 K L t v && follow e.2 K (t.1 :: L) r) = true at ok
    simp only [step,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨sep',seen'⟩,key'⟩,star⟩,i⟩,j⟩,k⟩,rest⟩ := ok
    have mat : Match P Q t.2 t.1 := ⟨read p q h i,read p q h j,read p q h k⟩
    have next := extend he p q (usable_iff.mp star).1 hu key' ins seen' sep' mat g
    exact ih ⟨List.mem_cons_of_mem _ ins.1,List.mem_cons_of_mem _ ins.2.1,
      List.mem_cons_of_mem _ ins.2.2.1,List.mem_cons_of_mem _ ins.2.2.2⟩ next rest

def Determines (e : Row) (K : Inputs) : Prop :=
  ∀ P Q : Model, Drawing P e.2 → Drawing Q e.2 → EqualOn P Q K → ∀ i j, P.d i j = Q.d i j

theorem sound (z : Record) (he : z.1 ∈ Rim.pending) (ok : verify z = true) :
    clean z.1.2 z.2.1 = true ∧ Checker.degreeSum z.1 + 2*z.2.1.length = 36 + 2 * excess z.1 ∧
    Determines z.1 z.2.1 := by
  obtain ⟨e,K,L,u,R⟩ := z
  simp only [verify,setup,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨c,cost⟩,⟨⟨mem,a⟩,b⟩⟩,end'⟩ := ok
  obtain ⟨star,seen'⟩ := usable_iff.mp a
  refine ⟨c,cost,?_⟩
  intro P Q p q h
  have g : Agree P Q L :=
    fun i hi j hj => read p q h (List.all_eq_true.mp (List.all_eq_true.mp b i hi) j hj)
  exact proceed he p q h star ⟨mem,seen'⟩ g R end'

end Eight.Pivot
