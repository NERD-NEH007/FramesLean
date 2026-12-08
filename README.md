# FramesLean

Machine-checked results on frames, in Lean 4 with Mathlib. The library grows by one folder per result. A result enters
the library only after an independent proof read and a clean rebuild from scratch.

Library DOI: 10.5281/zenodo.24987009.

Version 1 holds two results, both about complex 3 × 6 Parseval frames (3 × 6 complex matrices F with F F* = I), from
the paper "Erasure-robust Parseval frames: exact max–min minors and the optimality of unbiased bases",
DOI 10.5281/zenodo.24987005.

## Results

| Result | Lean (folder, pinned statement) | What is machine-checked | Axioms of the released theorems |
|---|---|---|---|
| M_C(3,6) = 1/24 | `Frames36/`, `Frames36/Statement.lean` (sha256 in SHA256SUMS) | The 1/24 bound (24 · min ≤ Σ over the 20 triples, for every complex 3 × 6 matrix), the two-MUB attainment, the 3 × 6 Cauchy–Binet identity and M_C(3,6) = 1/24 | propext, Classical.choice, Quot.sound |
| max τ = 1/2 − 1/√6 | `FramesTau/`, `FramesTau/Statement.lean` (sha256 in SHA256SUMS) | The bound τ(F) ≤ 1/2 − 1/√6 for every complex 3 × 6 Parseval frame, and its attainment by two MUBs | propext, Classical.choice, Quot.sound |

### Scope
- **Frames36.** "The 1/24 bound, the two-MUB attainment and M_C(3,6) = 1/24 are machine-checked in Lean 4 + Mathlib
  (axioms propext, Classical.choice, Quot.sound only)." The checked constants are `Frames36.Release.*`. The Lean proof
  follows the same route as the paper's proof (link lemma, rank lemma, five-point lemma, double count); it is not a
  line-by-line formalization (the five-point core uses a regrouped case split).
  - Uniqueness of the optimizer is not formalized; it is proved in the paper only.
- **FramesTau.** "machine-checked: max τ = 1/2 − 1/√6 over complex 3 × 6 Parseval frames, attained by two MUBs (Lean 4
  + Mathlib; propext, Classical.choice, Quot.sound)". The checked constants are `FramesTau.Release.tau_bound` (the
  bound), `FramesTau.Release2.F0_tau` (the attainment) and `Frames36.Release.F0_parseval` (the two-MUB frame is
  Parseval).
  - Uniqueness of the optimizer (the equality case of the bound) is not formalized; it is proved in the paper only.

## Lean names and the paper
The Lean names were chosen for this release; the last column gives the paper's numbers. They are the numbering of the
paper's version cited above and are refreshed when that numbering changes.

| Lean name | Statement in the paper | Number in the paper |
|---|---|---|
| `Frames36.Release.minor_bound`, `Frames36.Release.minor_bound_min` | the 1/24 bound for six vectors in ℂ³ (bound form, min form) | Theorem 3.1 |
| `Frames36.Release.F0_parseval`, `F0_ge`, `F0_sum` | the optimizer F_0 (two MUBs) is Parseval and attains 1/24 | Theorem 3.1 |
| `Frames36.Release.MC36` | M_C(3,6) = 1/24 | Theorem 3.1 |
| `Frames36.Release.cauchyBinet` | the Cauchy–Binet formula for 3 × 6 matrices | (classical, not numbered) |
| `Frames36.link_identity`, `Frames36.link_singular` | link lemma | Lemma 2.2 |
| `Frames36.rank_lemma` | rank lemma | Lemma 3.3 |
| `Frames36.five_point` (`FivePoint.lean`, `FivePointCore.lean`) | five-point lemma | Lemma 3.4 |
| `Frames36.sum_all` (`Count.lean`), `Frames36.minor_bound_proof` | the double count in the proof of the 1/24 bound | Theorem 3.1 (proof) |
| `FramesTau.Release.tau_bound` | the bound τ ≤ 1/2 − 1/√6 | Theorem 5.5 |
| `FramesTau.Release2.F0_tau` | τ(F_0) = 1/2 − 1/√6 | (computed in the text) |
| `FramesTau.vertex_sum` | the minors through a column sum to its squared norm | Lemma 2.3 |
| `FramesTau.box_gt` (`Spectral.lean`) | box lemma, strict form | Lemma 5.3 |
| `FramesTau.weighted_five_point`, `FramesTau.weighted_five_point_core` (`WeightedFivePoint.lean`, `WeightedFivePointCore.lean`) | weighted five-point lemma | Lemma 5.4 |
| `FramesTau.tau_bound_proof` (`TauBound.lean`) | the proof of the bound on τ | Theorem 5.5 (proof) |

## What "pinned" means
Each result has one statement file. Its statements were fixed before any proof was written (later edits changed
comments and theorem names only; the statements' content is unchanged), and the file is pinned by its sha256 in SHA256SUMS. The proofs live in other files. Each released
theorem is restated in the folder's `Release` file (`Release.lean`, and `Release2.lean` for the attainment of τ) and
tied to the pinned statement by `rfl` on its type. So the released theorem is, definitionally, the pinned statement.
The pinned files keep their own `sorry` placeholders; this is expected. `#print axioms` shows `sorryAx` for the pinned
names, and only the three standard axioms for the released ones. `FramesTau/Statement.lean` reuses the definitions of
`Frames36/Statement.lean` unchanged.

## Known build warnings
The build prints linter warnings: unused tactics and "this tactic is never executed" in `Frames36/Attain.lean`
(generated proofs), unused simp arguments, unused variable names in `FramesTau/WeightedFivePointCore.lean`, and one
`push_neg` deprecation. They do not affect the proofs (the kernel checks every proof; the axiom audit is the check of record).
The build check does not ignore them: `ci/warning_baseline.tsv` pins their exact count per file and message, and any
new or extra warning fails the check.

## Layout
```
lean-toolchain, lakefile.toml   one shared pin: Lean v4.33.0, Mathlib db584cd6d46c92f209a44c0f1c829460d327499d
Frames36/                       M_C(3,6) = 1/24 (README.md: modules and notes)
FramesTau/                      max τ = 1/2 − 1/√6 (README.md: modules and notes)
ci/                             the build check (with the warning baseline) and the axiom audit
SHA256SUMS                      the sha256 of every other file of the library
LICENSE, NOTICE                 Apache-2.0
```

## Build and check
```
sha256sum -c SHA256SUMS
lake exe cache get
lake build Frames36 FramesTau 2>&1 | tee build.log
find Frames36 FramesTau -name '*.lean' | LC_ALL=C sort | sed 's#\.lean$##; s#/#.#g' > modules.txt
bash ci/check_build.sh build.log modules.txt
for f in Frames36/AxiomAudit.lean FramesTau/AxiomAudit.lean FramesTau/AxiomAudit2.lean; do
  lake env lean "$f"; done 2>&1 | tee audit.log
python3 -I ci/audit_check.py audit.log
```
- `sha256sum -c SHA256SUMS` checks every file, the two pinned statements included, before anything is built.
- `ci/check_build.sh` requires that every module is built, that there are no errors, that `sorry` appears only in
  the two pinned statements (with fixed counts: 6 and 2), and that the warnings equal `ci/warning_baseline.tsv`.
- `ci/audit_check.py` compares every `#print axioms` line with one expected table.

## License
Apache-2.0 (LICENSE, NOTICE).
