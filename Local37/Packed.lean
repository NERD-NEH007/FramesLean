import Local37.IntegerGram

namespace Local37
/-- Evaluation in ascending powers of an integer radix. -/
def packInt (q : Int) : List Int → Int
  | [] => 0
  | x :: xs => x + q * packInt q xs

/-- No signed coefficient can be hidden by carries under a strict one-radix bound. -/
theorem pack_zero {q : Int} (hq : 0 < q) (xs : List Int)
    (hb : ∀ x ∈ xs, -q < x ∧ x < q) (hp : packInt q xs = 0) :
    ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [packInt] at hp
    have ha := hb a (by simp)
    have ht : packInt q xs = 0 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · have hu : packInt q xs ≤ -1 := by omega
        have := mul_le_mul_of_nonneg_left hu hq.le
        linarith
      · have hl : 1 ≤ packInt q xs := by omega
        have := mul_le_mul_of_nonneg_left hl hq.le
        linarith
    rw [ht, mul_zero, add_zero] at hp
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · exact h.trans hp
    · exact ih (fun u hu => hb u (List.mem_cons_of_mem _ hu)) ht x h

/-- Wide digits use the same base for K, F columns and the nonnegative slack. -/
def lanes (cols : List Nat) (i : Nat) : List Int :=
  cols.map fun col => (((col >>> (128*i)) % 2^128 : Nat) : Int) - 2^24

def packedRow (k slack ones : Nat) (cols : List Nat) (i : Nat) : Bool :=
  let coeff := lanes cols i
  let products := List.zipWith (fun f (c : Nat) => f * ((c : Int) - 2^24*(ones : Int))) coeff cols
  decide (4096*((k : Int) - 2^40*(ones : Int)) - products.sum =
    (slack : Int) + (ones : Int))

/-- Verify that every lane has at most b bits, including the highest lane. -/
def boundedDigits (x ones n b : Nat) : Bool :=
  x < 2^(128*n) && (x &&& (ones*(2^b-1))) == x

def packedOK (ks slack cols : List Nat) : Bool :=
  let n := ks.length
  let ones := (2^(128*n)-1)/(2^128-1)
  ks.length == slack.length && cols.length < 256 &&
    cols.all (fun x => boundedDigits x ones n 25) &&
    (ks.zip slack).zipIdx.all (fun ((k,s),i) =>
      boundedDigits k ones n 41 && boundedDigits s ones n 99 && packedRow k s ones cols i)
end Local37
