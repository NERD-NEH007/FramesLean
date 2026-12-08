/-
FramesTau.Statement: the pinned statement of the bound on tau for complex 3 x 6 Parseval frames.

Definitions are those of `Frames36.Statement` (unchanged); this file adds no definition.

For a complex 3 x 6 matrix F with columns f_0, ..., f_5 and a triple I of columns, A_I = F_I F_I* (3 x 3, Hermitian,
positive semidefinite), and for psi in C^3
    psi* A_I psi = sum_{j in I} |f_j* psi|^2,   f_j* psi = sum_r conj(F r j) psi r.
tau(F) = min over the 20 triples I of lambda_min(A_I), and lambda_min(A_I) = min over psi != 0 of psi* A_I psi / |psi|^2
(attained: an eigenvector of the least eigenvalue). Hence

    tau(F) <= tau*   iff   there are a triple I and a vector psi != 0 with  psi* A_I psi <= tau* |psi|^2,

and that right-hand side is what `tau_bound` states, with tau* = 1/2 - 1/sqrt 6 written out (no `tau` is defined).
In the frame/POVM reading: for every Parseval F some three columns and some state psi satisfy
sum_{j in I} |<f_j, psi>|^2 <= tau* |psi|^2.

* `tau_bound` (the bound on tau): every complex 3 x 6 Parseval frame (F F* = I_3) has tau(F) <= 1/2 - 1/sqrt 6.
  No assumption on the column norms.
* `F0_tau` (attainment): the two-MUB frame F0 of Frames36 has psi* A_I psi >= tau* |psi|^2 for every triple I and
  every psi, i.e. tau(F0) >= tau*. With `tau_bound` and `Frames36.F0_parseval` this gives max tau = tau* over complex
  3 x 6 Parseval frames.
* Uniqueness of the optimizer (tau(F) = tau* only for two MUBs): proved in the paper; not stated or formalized here.

Each `sorry` below is the placeholder of a pinned theorem; the proofs are in the other modules, and Release.lean and
Release2.lean tie the released theorems to the pinned names by `rfl`. Nothing in this file is a claim of proof.
The sanity check that the inline sum equals psi* A_I psi with A_I = F_I F_I* (Mathlib matrices) is in
StatementChecks.lean, proved there.
-/
import Frames36.Statement

namespace FramesTau

open Frames36 Matrix

/-- **The bound on tau**: for every complex 3 x 6 Parseval frame `F` there are a triple
`t = (a, b, c)` of columns and a nonzero `ψ` with `ψ* A_t ψ ≤ (1/2 - 1/√6) |ψ|²`, i.e. `τ(F) ≤ 1/2 - 1/√6`. -/
theorem tau_bound (F : Matrix (Fin 3) (Fin 6) ℂ) (hF : F * Fᴴ = 1) :
    ∃ t ∈ triples, ∃ ψ : Fin 3 → ℂ, ψ ≠ 0 ∧
      Complex.normSq (∑ r, star (F r t.1) * ψ r) + Complex.normSq (∑ r, star (F r t.2.1) * ψ r)
          + Complex.normSq (∑ r, star (F r t.2.2) * ψ r)
        ≤ (1 / 2 - 1 / Real.sqrt 6) * ∑ r, Complex.normSq (ψ r) := by
  sorry

/-- **Attainment**: `τ(F0) ≥ 1/2 - 1/√6` for the two-MUB frame `F0` of Frames36. -/
theorem F0_tau : ∀ t ∈ triples, ∀ ψ : Fin 3 → ℂ,
    (1 / 2 - 1 / Real.sqrt 6) * ∑ r, Complex.normSq (ψ r) ≤
      Complex.normSq (∑ r, star (F0 r t.1) * ψ r) + Complex.normSq (∑ r, star (F0 r t.2.1) * ψ r)
        + Complex.normSq (∑ r, star (F0 r t.2.2) * ψ r) := by
  sorry

end FramesTau
