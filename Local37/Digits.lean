import Mathlib.Algebra.BigOperators.Fin
import Local37.Packed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Local37
abbrev radix : Nat := 2^128
def digit (x j : Nat) : Nat := x/radix^j % radix

def evalDigits (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | m+1 => f 0 + radix * evalDigits m (fun j => f (j+1))

theorem eval_sub (n : Nat) (f g : Nat → Int) :
    evalDigits n (fun j => f j-g j) = evalDigits n f-evalDigits n g := by
  induction n generalizing f g with
  | zero => simp [evalDigits]
  | succ n ih =>
    simp only [evalDigits]
    rw [ih (fun j => f (j+1)) (fun j => g (j+1))]; ring

theorem eval_add (n : Nat) (f g : Nat → Int) :
    evalDigits n (fun j => f j+g j) = evalDigits n f+evalDigits n g := by
  induction n generalizing f g with
  | zero => simp [evalDigits]
  | succ n ih =>
    simp only [evalDigits]
    rw [ih (fun j => f (j+1)) (fun j => g (j+1))]; ring

theorem eval_mul (n : Nat) (a : Int) (f : Nat → Int) :
    evalDigits n (fun j => a*f j) = a*evalDigits n f := by
  induction n generalizing f with
  | zero => simp [evalDigits]
  | succ n ih =>
    simp only [evalDigits]
    rw [ih (fun j => f (j+1))]; ring

theorem eval_fin_sum {k} (n : Nat) (f : Fin k → Nat → Int) :
    evalDigits n (fun j => ∑ s, f s j) = ∑ s, evalDigits n (f s) := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    simpa using eval_mul n 0 (fun _ => 0)
  | succ k ih =>
    simp only [Fin.sum_univ_succ,eval_add,ih (fun s => f s.succ)]

theorem digit_shift (x j : Nat) : digit x (j+1) = digit (x/radix) j := by
  simp only [digit,Nat.div_div_eq_div_mul,pow_succ']
theorem digit_bits (x j : Nat) : (x >>> (128*j)) % 2^128 = digit x j := by
  rw [Nat.shiftRight_eq_div_pow,pow_mul]; rfl

theorem eval_decode (n x : Nat) (h : x < radix^n) :
    evalDigits n (fun j => (digit x j : Int)) = (x:Int) := by
  induction n generalizing x with
  | zero => simp_all [evalDigits]
  | succ n ih =>
    have hl : x/radix < radix^n := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using h)
    simp only [evalDigits,digit_shift,ih _ hl]
    change ↑(x / 1 % radix) + (radix:Int)*↑(x/radix) = (x:Int)
    rw [Nat.div_one]; exact_mod_cast Nat.mod_add_div x radix

def repunit : Nat → Nat
  | 0 => 0
  | n+1 => 1 + radix * repunit n

theorem repunit_formula (n) : (radix-1)*repunit n+1 = radix^n := by
  induction n with
  | zero => simp [repunit]
  | succ n ih =>
    rw [pow_succ',← ih,repunit]
    change (2^128-1)*(1+2^128*repunit n)+1 = 2^128*((2^128-1)*repunit n+1)
    omega

theorem repunit_div (n) : (2^(128*n)-1)/(2^128-1) = repunit n := by
  rw [pow_mul,← repunit_formula]
  simp [radix]
theorem eval_ones (n) : evalDigits n (fun _ => 1) = repunit n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [evalDigits,repunit,ih]

theorem eval_unique (n : Nat) (f : Nat → Int) (hb : ∀ j<n, -(radix:Int)<f j ∧ f j<radix)
    (hz : evalDigits n f=0) : ∀ j<n, f j=0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let t := evalDigits n (fun j => f (j+1))
    change f 0 + (radix:Int)*t=0 at hz
    have b := hb 0 (Nat.zero_lt_succ _)
    have ht : t=0 := by change f 0 + (2^128:Int)*t=0 at hz; norm_num [radix] at b hz; omega
    rw [ht,mul_zero,add_zero] at hz
    intro j hj
    cases j with
    | zero => exact hz
    | succ j => exact ih _ (fun j hj => hb _ (by omega)) ht j (by omega)

theorem digit_uniform (n c j : Nat) (hc : c < radix) (hj : j<n) :
    digit (repunit n*c) j = c := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    have he : repunit (n+1)*c = c+radix*(repunit n*c) := by rw [repunit]; ring
    rw [he]
    cases j with
    | zero => simp [digit,Nat.mod_eq_of_lt hc]
    | succ j =>
      rw [digit_shift, Nat.add_mul_div_left _ _ (by decide : 0<radix),Nat.div_eq_of_lt hc,zero_add]
      exact ih _ (by omega)

theorem checked_bounds {x n b : Nat} (hb : b≤128)
    (h : boundedDigits x (repunit n) n b=true) :
    x<radix^n ∧ ∀ j<n, digit x j < 2^b := by
  simp only [boundedDigits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨by simpa [radix,pow_mul] using h.1,?_⟩
  intro j hj
  have hh := congrArg (fun a : Nat => (a >>> (128*j)) % 2^128) h.2
  simp only [Nat.shiftRight_and_distrib,Nat.and_mod_two_pow,digit_bits] at hh
  have hc : 2^b-1 < radix := by
    have hh : 2^b ≤ (2:Nat)^128 := Nat.pow_le_pow_right (by decide) hb
    have hp : 0 < (2:Nat)^b := by positivity
    change 2^b-1 < 2^128
    omega
  rw [digit_uniform _ _ _ hc hj] at hh
  rw [← hh]
  exact Nat.and_lt_two_pow _ (by have := Nat.two_pow_pos b; omega)
end Local37
