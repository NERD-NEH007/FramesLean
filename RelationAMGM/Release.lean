import RelationAMGM.Proof

/-!
The six pinned theorems, word for word, proved from `RelationAMGM.Proof`. Each is tied to its pinned version by `rfl`.
The first five are universe polymorphic: without named universes Lean gives the two sides of a tie different universe
levels and `rfl` fails, so their ties name the same levels on both sides.
-/
namespace RelationAMGM.Release

variable {T R : Type*} {J : R → Type*} [Fintype T] [Fintype R] [∀ ρ, Fintype (J ρ)]

/-- Step 1: weighted AM-GM on the size line. -/
theorem size_step (x c w : T → ℝ) (d : ℕ) (H : ℝ)
    (hx : ∀ S, 0 < x S) (hc : ∀ S, 0 ≤ c S) (hcw : ∀ S, 0 < w S → 0 < c S)
    (hw : ∀ S, 0 ≤ w S) (hw1 : ∑ S, w S = 1) (hH : ∑ S, c S * x S ^ d ≤ H) :
    ∑ S, w S * Real.log (c S / w S) + (d : ℝ) * ∑ S, w S * Real.log (x S) ≤ Real.log H :=
  (RelationAMGM.Proof.size_ineq x c w d H hx hc hcw hw hw1 hH).2

/-- Step 2: weighted AM-GM on one relation. -/
theorem relation_step {J' : Type*} [Fintype J'] (x : T → ℝ) (ex : T → ℕ) (ey : J' → T → ℕ) (theta : J' → ℝ)
    (hx : ∀ S, 0 < x S) (htheta : ∀ j, 0 < theta j) (htheta1 : ∑ j, theta j = 1)
    (hrel : ∑ j, mono (ey j) x ≤ mono ex x) :
    ∑ j, theta j * ((∑ S, (ey j S : ℝ) * Real.log (x S)) - Real.log (theta j))
      ≤ ∑ S, (ex S : ℝ) * Real.log (x S) :=
  RelationAMGM.Proof.relation_ineq x ex ey theta hx (fun j => (htheta j).le) htheta1 hrel

/-- Steps 1 to 3: the certified product, in logarithms. -/
theorem log_bound (x c w : T → ℝ) (d : ℕ) (H : ℝ) (lam : R → ℝ) (theta : (ρ : R) → J ρ → ℝ)
    (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ)
    (hx : ∀ S, 0 < x S) (hc : ∀ S, 0 ≤ c S) (hcw : ∀ S, 0 < w S → 0 < c S)
    (hw : ∀ S, 0 ≤ w S) (hw1 : ∑ S, w S = 1) (hH : ∑ S, c S * x S ^ d ≤ H)
    (hlam : ∀ ρ, 0 ≤ lam ρ) (htheta : ∀ ρ j, 0 < theta ρ j) (htheta1 : ∀ ρ, ∑ j, theta ρ j = 1)
    (hrel : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x) :
    logC c w lam theta + ∑ S, alpha d w lam theta ex ey S * Real.log (x S) ≤ Real.log H :=
  (RelationAMGM.Proof.log_ineq x c w d H lam theta ex ey hx hc hcw hw hw1 hH hlam (fun ρ j => (htheta ρ j).le)
    htheta1 hrel).2

/-- **The certificate inequality.** `C m ^ d ≤ H`. -/
theorem certified_bound (x c w : T → ℝ) (d : ℕ) (H m : ℝ) (lam : R → ℝ) (theta : (ρ : R) → J ρ → ℝ)
    (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ)
    (hx : ∀ S, 0 < x S) (hc : ∀ S, 0 ≤ c S) (hcw : ∀ S, 0 < w S → 0 < c S)
    (hw : ∀ S, 0 ≤ w S) (hw1 : ∑ S, w S = 1) (hH : ∑ S, c S * x S ^ d ≤ H)
    (hlam : ∀ ρ, 0 ≤ lam ρ) (htheta : ∀ ρ j, 0 < theta ρ j) (htheta1 : ∀ ρ, ∑ j, theta ρ j = 1)
    (hrel : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x)
    (halpha : ∀ S, 0 ≤ alpha d w lam theta ex ey S) (hsum : ∑ S, alpha d w lam theta ex ey S = d)
    (hm : 0 < m) (hmx : ∀ S, m ≤ x S) :
    Real.exp (logC c w lam theta) * m ^ d ≤ H :=
  RelationAMGM.Proof.certified_ineq x c w d H m lam theta ex ey hx hc hcw hw hw1 hH hlam
    (fun ρ j => (htheta ρ j).le) htheta1 hrel halpha hsum hm hmx

/-- Frame form: `d = 2`, `c = 1`, size `∑ x ^ 2`; the least share is at most `1 / C`. -/
theorem share_bound (x w : T → ℝ) (m : ℝ) (lam : R → ℝ) (theta : (ρ : R) → J ρ → ℝ)
    (ex : R → T → ℕ) (ey : (ρ : R) → J ρ → T → ℕ)
    (hx : ∀ S, 0 < x S) (hw : ∀ S, 0 ≤ w S) (hw1 : ∑ S, w S = 1)
    (hlam : ∀ ρ, 0 ≤ lam ρ) (htheta : ∀ ρ j, 0 < theta ρ j) (htheta1 : ∀ ρ, ∑ j, theta ρ j = 1)
    (hrel : ∀ ρ, ∑ j, mono (ey ρ j) x ≤ mono (ex ρ) x)
    (halpha : ∀ S, 0 ≤ alpha 2 w lam theta ex ey S) (hsum : ∑ S, alpha 2 w lam theta ex ey S = 2)
    (hm : 0 < m) (hmx : ∀ S, m ≤ x S) :
    m ^ 2 / ∑ S, x S ^ 2 ≤ Real.exp (- logC (fun _ => 1) w lam theta) :=
  RelationAMGM.Proof.share_ineq x w m lam theta ex ey hx hw hw1 hlam (fun ρ j => (htheta ρ j).le) htheta1 hrel
    halpha hsum hm hmx

/-- The bound is attained: three equal variables, no relation, uniform weights give `C = 3`. -/
theorem sharp_example :
    Real.exp (logC (T := Fin 3) (R := Fin 0) (J := fun _ => Fin 1)
      (fun _ => 1) (fun _ => 1 / 3) (fun _ => 0) (fun _ _ => 1)) = 3 :=
  RelationAMGM.Proof.sharp_value

end RelationAMGM.Release

universe u v w

example : type_of% @RelationAMGM.Release.size_step.{u} = type_of% @RelationAMGM.size_step.{u} := rfl
example : type_of% @RelationAMGM.Release.relation_step.{u, v} = type_of% @RelationAMGM.relation_step.{u, v} := rfl
example : type_of% @RelationAMGM.Release.log_bound.{u, v, w} = type_of% @RelationAMGM.log_bound.{u, v, w} := rfl
example : type_of% @RelationAMGM.Release.certified_bound.{u, v, w} = type_of% @RelationAMGM.certified_bound.{u, v, w} := rfl
example : type_of% @RelationAMGM.Release.share_bound.{u, v, w} = type_of% @RelationAMGM.share_bound.{u, v, w} := rfl
example : type_of% @RelationAMGM.Release.sharp_example = type_of% @RelationAMGM.sharp_example := rfl
