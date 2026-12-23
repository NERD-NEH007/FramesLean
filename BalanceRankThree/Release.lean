import BalanceRankThree.Proof

/-!
The eleven pinned theorems, word for word, in the namespace `BalanceRankThree.Release`. Every proof cites
`BalanceRankThree.Pf.*` by its full name. The pinned names `BalanceRankThree.*` in `Statement.lean` still hold `sorry` and
occur here only in the type comparisons at the end.
-/
namespace BalanceRankThree.Release
open Matrix

variable {r n : ℕ}

/-! ### 1: the balanced frame -/

theorem hex_minor_ne_zero (c : Fin 3 ↪o Fin 6) : minor hexFrame c ≠ 0 :=
  BalanceRankThree.Pf.minor_hex_ne_zero c

theorem hex_leastShare : leastShare hexFrame = 1 / 72 :=
  BalanceRankThree.Pf.share_hex

/-- The ties are exactly the six consecutive triples. -/
theorem hex_ties (c : Fin 3 ↪o Fin 6) : minor hexFrame c = least hexFrame ↔ cols c ∈ consec :=
  BalanceRankThree.Pf.ties_hex c

/-! ### 2: balance, with unique weights -/

theorem hex_balanced : GBalanced hexFrame hexWeight :=
  BalanceRankThree.Pf.balanced_hex

theorem hex_weight_unique (w : (Fin 3 ↪o Fin 6) → ℝ) (hw : GBalanced hexFrame w) : w = hexWeight :=
  BalanceRankThree.Pf.weight_unique w hw

/-! ### 3: a better frame -/

theorem int_leastShare : leastShare intFrame = 149769 / 5639752 :=
  BalanceRankThree.Pf.share_int

theorem hex_lt_int : leastShare hexFrame < leastShare intFrame :=
  BalanceRankThree.Pf.share_hex_lt_share_int

/-! ### Invariance and the Parseval case -/

theorem gl_invariant (F : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin r) (Fin r) ℝ) (hG : G.det ≠ 0)
    (hF : (F * Fᴴ).det ≠ 0) :
    leastShare (G * F) = leastShare F ∧ (∀ c, minor (G * F) c = least (G * F) ↔ minor F c = least F) ∧
      ∀ w, GBalanced (G * F) w ↔ GBalanced F w :=
  BalanceRankThree.Pf.invariant_of_det_ne_zero F G hG

theorem parseval_reduction (F : Matrix (Fin r) (Fin n) ℝ) (hF : F ∈ parseval ℝ r n) :
    leastShare F = least F ∧ ∀ w, GBalanced F w ↔ Balanced F w :=
  BalanceRankThree.Pf.parseval_case F hF

theorem exists_parseval_normalization (F : Matrix (Fin r) (Fin n) ℝ) (hF : (F * Fᴴ).det ≠ 0) :
    ∃ G : Matrix (Fin r) (Fin r) ℝ, G.det ≠ 0 ∧ G * F ∈ parseval ℝ r n :=
  BalanceRankThree.Pf.exists_normalization F hF

/-! ### 4: balance is not sufficient at rank three -/

/-- A Parseval `3 × 6` frame, balanced with positive weight on every tie and with no other balancing weights, whose least
squared minor `1/72` is beaten by another Parseval frame (`149769/5639752`). Compare
`BalanceLaw.exists_balanced_of_isLocalMaxOn`. -/
theorem not_sufficient :
    ∃ F ∈ parseval ℝ 3 6, least F = 1 / 72 ∧
      (∃ w, Balanced F w ∧ (∀ c, minor F c = least F → 0 < w c) ∧ ∀ w', Balanced F w' → w' = w) ∧
      ∃ F' ∈ parseval ℝ 3 6, least F' = 149769 / 5639752 ∧ least F < least F' :=
  BalanceRankThree.Pf.balance_not_sufficient

end BalanceRankThree.Release

/-! The released types are the pinned types. -/
example : type_of% @BalanceRankThree.Release.hex_minor_ne_zero = type_of% @BalanceRankThree.hex_minor_ne_zero := rfl
example : type_of% @BalanceRankThree.Release.hex_leastShare = type_of% @BalanceRankThree.hex_leastShare := rfl
example : type_of% @BalanceRankThree.Release.hex_ties = type_of% @BalanceRankThree.hex_ties := rfl
example : type_of% @BalanceRankThree.Release.hex_balanced = type_of% @BalanceRankThree.hex_balanced := rfl
example : type_of% @BalanceRankThree.Release.hex_weight_unique = type_of% @BalanceRankThree.hex_weight_unique := rfl
example : type_of% @BalanceRankThree.Release.int_leastShare = type_of% @BalanceRankThree.int_leastShare := rfl
example : type_of% @BalanceRankThree.Release.hex_lt_int = type_of% @BalanceRankThree.hex_lt_int := rfl
example : type_of% @BalanceRankThree.Release.gl_invariant = type_of% @BalanceRankThree.gl_invariant := rfl
example : type_of% @BalanceRankThree.Release.parseval_reduction = type_of% @BalanceRankThree.parseval_reduction := rfl
example : type_of% @BalanceRankThree.Release.exists_parseval_normalization = type_of% @BalanceRankThree.exists_parseval_normalization := rfl
example : type_of% @BalanceRankThree.Release.not_sufficient = type_of% @BalanceRankThree.not_sufficient := rfl
