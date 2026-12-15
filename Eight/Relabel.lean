import Eight.Prefix

/-! A move must give a permutation of all eight sites and preserve every
ordered pair in the enlarged prefix, including nonedges. -/
namespace Eight.Census
open Quad

def digit (p t : ℕ) : Site := Fin.ofNat 8 (p >>> (3*t))
def rename (p : ℕ) (i : Site) := digit p i.val

def aligns (n : ℕ) (f g : Bits) (p : ℕ) : Bool :=
  sites.all fun i =>
    rename (p >>> 24) (rename p i) == i &&
    (if i.val < n then decide ((rename p i).val < n) &&
      sites.all (fun j => if j.val < n then g i j == f (rename p i) (rename p j) else true)
    else true)

theorem Placed.rename {X : Stationary} {n p : ℕ} {f g : Bits}
    (h : Placed X n f) (ok : aligns n f g p = true) : Placed X n g := by
  obtain ⟨σ,r⟩ := h
  have row (i : Site) := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp ok i (mem_sites _))
  have inj : Function.Injective (Census.rename p) :=
    Function.LeftInverse.injective (g := Census.rename (p >>> 24))
      (fun i => eq_of_beq (row i).1)
  let τ : Equiv.Perm Site := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  refine ⟨τ.trans σ,?_⟩
  intro i j hi hj
  have a := (row i).2
  have b := (row j).2
  rw [if_pos hi,Bool.and_eq_true] at a
  rw [if_pos hj,Bool.and_eq_true] at b
  have d := List.all_eq_true.mp a.2 j (mem_sites _)
  rw [if_pos hj] at d
  rw [eq_of_beq d]
  exact r _ _ (of_decide_eq_true a.1) (of_decide_eq_true b.1)

def pair (f : Bits) (n : ℕ) (x y : Site) :=
  f x y && decide (x.val < n) && decide (y.val < n)

def twin (f : Bits) (n : ℕ) (x y a : Site) :=
  f x a && f y a && decide (a.val < n)

def clique (f : Bits) (n : ℕ) (x y a b : Site) :=
  pair f n x y && twin f n x y a && twin f n x y b && f a b

def triple (f : Bits) (n : ℕ) (x y a b c : Site) :=
  pair f n x y && twin f n x y a && twin f n x y b && twin f n x y c &&
    decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c)

variable {X : Stationary} {n : ℕ} {f : Bits} {x y a b c : Site}

theorem Placed.clique (h : Placed X n f) (s : X.Screen)
    (bad : Census.clique f n x y a b = true) : False := by
  obtain ⟨σ,p⟩ := h
  simp only [Census.clique,pair,twin,Bool.and_eq_true,decide_eq_true_eq] at bad
  obtain ⟨⟨⟨⟨⟨xy,hx⟩,hy⟩,⟨⟨xa,ya⟩,ha⟩⟩,⟨⟨xb,yb⟩,hb⟩⟩,ab⟩ := bad
  exact s.no_four _ _ _ _ ((p _ _ hx hy).mp xy) ((p _ _ hx ha).mp xa)
    ((p _ _ hy ha).mp ya) ((p _ _ hx hb).mp xb) ((p _ _ hy hb).mp yb) ((p _ _ ha hb).mp ab)

theorem Placed.triple (h : Placed X n f) (s : X.Screen)
    (bad : Census.triple f n x y a b c = true) : False := by
  obtain ⟨σ,p⟩ := h
  simp only [Census.triple,pair,twin,Bool.and_eq_true,decide_eq_true_eq] at bad
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨xy,hx⟩,hy⟩,⟨⟨xa,ya⟩,ha⟩⟩,⟨⟨xb,yb⟩,hb⟩⟩,⟨⟨xc,yc⟩,hc⟩⟩,ab⟩,ac⟩,bc⟩ := bad
  exact s.edge_triangles _ _ _ _ _ ((p _ _ hx hy).mp xy) ((p _ _ hx ha).mp xa)
    ((p _ _ hy ha).mp ya) ((p _ _ hx hb).mp xb) ((p _ _ hy hb).mp yb)
    ((p _ _ hx hc).mp xc) ((p _ _ hy hc).mp yc) (σ.injective.ne ab)
    (σ.injective.ne ac) (σ.injective.ne bc)

end Eight.Census
