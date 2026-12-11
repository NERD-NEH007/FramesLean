import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace ETF6
abbrev V := Fin 11 → ℤ
def basis (i : Fin 11) : V := fun j => if j=i then 1 else 0
abbrev Pairing := Fin 2 → V
abbrev Row := Fin 3 → Pairing
abbrev Moment := Fin 15 → Row
abbrev Targets := Fin 20 → V
def linear : List ℤ → List V → V
  | a::as, v::vs => a • v + linear as vs
  | _,_ => 0

inductive ProofTree
  | bad (w : List ℤ)
  | hit (t : Fin 20) (w : List ℤ)
  | pairs (i : Fin 15) (a b c : ProofTree)
  | realPhase (i : Fin 11) (w : List ℤ) (a b : ProofTree)

def check (M : Moment) (T : Targets) : ProofTree → List V → Bool
  | .bad w, hs => decide (linear w hs = basis 0)
  | .hit t w, hs => decide (linear w hs = T t)
  | .pairs i a b c, hs =>
      check M T a (M i 0 0 :: M i 0 1 :: hs) &&
      check M T b (M i 1 0 :: M i 1 1 :: hs) &&
      check M T c (M i 2 0 :: M i 2 1 :: hs)
  | .realPhase i w a b, hs =>
      decide (linear w hs = basis i + basis i) &&
      check M T a (basis i :: hs) && check M T b ((basis i + basis 0) :: hs)

theorem checked_pairs {M : Moment} {T : Targets} {i : Fin 15} {hs : List V}
    {a b c : ProofTree} (ha : check M T a (M i 0 0 :: M i 0 1 :: hs)=true)
    (hb : check M T b (M i 1 0 :: M i 1 1 :: hs)=true)
    (hc : check M T c (M i 2 0 :: M i 2 1 :: hs)=true) :
    check M T (.pairs i a b c) hs=true := by simp [check,ha,hb,hc]

theorem checked_real {M : Moment} {T : Targets} {i : Fin 11} {w : List ℤ} {hs : List V}
    {a b : ProofTree} (hw : linear w hs = basis i + basis i)
    (ha : check M T a (basis i :: hs)=true)
    (hb : check M T b ((basis i + basis 0) :: hs)=true) :
    check M T (.realPhase i w a b) hs=true := by simp [check,hw,ha,hb]

section
variable {G : Type*} [AddCommGroup G] (f : V →+ G)
private theorem linear_zero (ws : List ℤ) (hs : List V) (hz : ∀ x ∈ hs, f x=0) :
    f (linear ws hs)=0 := by
  induction ws generalizing hs with
  | nil => simp [linear]
  | cons a ws ih =>
    cases hs with
    | nil => simp [linear]
    | cons b bs =>
      simp [linear,hz b (by simp),ih bs (fun x hx => hz x (by simp [hx]))]

theorem check_sound (M : Moment) (T : Targets) (tree : ProofTree)
    (sgn : f (basis 0)≠0)
    (tors : ∀ i, f (basis i+basis i)=0 → f (basis i)=0 ∨ f (basis i+basis 0)=0)
    (rows : ∀ i, ∃ k : Fin 3, ∀ j, f (M i k j)=0)
    (hs : List V) (hz : ∀ x∈hs, f x=0) (ok : check M T tree hs=true) :
    ∃ t, f (T t)=0 := by
  induction tree generalizing hs with
  | bad w =>
    have he := of_decide_eq_true ok
    exact False.elim (sgn (he ▸ linear_zero f w hs hz))
  | hit t w =>
    have he := of_decide_eq_true ok
    exact ⟨t, he ▸ linear_zero f w hs hz⟩
  | realPhase i w a b ia ib =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases tors i (ok.1.1 ▸ linear_zero f w hs hz) with ha|hb
    · exact ia _ (by simpa [ha] using hz) ok.1.2
    · exact ib _ (by simpa [hb] using hz) ok.2
  | pairs i a b c ia ib ic =>
    simp only [check,Bool.and_eq_true] at ok
    obtain ⟨k,hk⟩ := rows i
    have ext (j : Fin 3) (hj : ∀ n, f (M i j n)=0) :
      ∀ x∈ M i j 0 :: M i j 1 :: hs, f x=0 := by simpa [hj] using hz
    refine Fin.cases (fun h => ia _ (ext 0 h) ok.1.1)
      (Fin.cases (fun h => ib _ (ext 1 h) ok.1.2)
        (Fin.cases (fun h => ic _ (ext 2 h) ok.2) (fun x => Fin.elim0 x))) k hk
end
end ETF6
