# Changelog

## 1.10.0
Two folders added. The files of version 1.9.0 are unchanged except README.md, CHANGELOG.md, `lakefile.toml`,
`ci/audit_check.py`, `ci/check_build.sh`, `ci/warning_baseline.tsv`, the build workflow and SHA256SUMS. The toolchain is
unchanged (Lean v4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474). The build workflow builds the new folders and
runs their two audit files (`AxiomAudit.lean` of each); its time limits are unchanged (90 minutes for the build step,
100 for the job).
- `DeficitIdentity/`: for positive vectors F and x satisfying the same finitely many monomial relations, and weights w
  and multipliers λ with Σ w = 1 and 2 share(F) − 2 w = Σ_ρ λ_ρ a_ρ, the identity G_w(F) − G_w(x) = K + Σ_ρ λ_ρ B_ρ with
  K and B_ρ Kullback–Leibler divergences; its consequences when every λ_ρ ≥ 0.
- `RelationAMGM/`: the certificate inequality C m^d ≤ H from weighted AM–GM on a size line and on monomial relations;
  for d = 2 and c = 1, m²/Σ x² ≤ 1/C. The inequality only: no certificate and no certificate checker is formalized.
- Two pinned statement files are added, one `Statement.lean` per new folder (thirty-four in total). Their statements
  keep a `sorry` placeholder, as those of Frames36 and FramesTau do.

## 1.9.0
One folder added. The files of version 1.8.0 are unchanged except README.md, CHANGELOG.md, `lakefile.toml`,
`ci/audit_check.py`, `ci/check_build.sh`, `ci/warning_baseline.tsv`, the build workflow and SHA256SUMS. The toolchain is
unchanged (Lean v4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474). The build workflow builds the new folder and
runs its audit file (`AxiomAudit.lean`); its time limits are unchanged (90 minutes for the build step,
100 for the job).
- `FrameDeletion/`: the deletion rule for the least share of a real k × (n + 1) matrix F with k ≤ n and every k × k
  minor nonzero: 1/share(F) ≥ (Σ_i 1/v_i)/(n + 1 − k) whenever every one-column deletion F_i has share at most v_i;
  the form with one bound for every deletion; some deletion keeps share at least ((n + 1)/(n + 1 − k)) share(F); the
  three-row form (the deletion rule of the real three-row paper, 10.5281/zenodo.25139023); and the double count Σ_i total(F_i) = (n + 1 − k) total(F).
- One pinned statement file is added, `FrameDeletion/Statement.lean` (thirty-two in total). Its statements
  keep a `sorry` placeholder, as those of Frames36 and FramesTau do.

## 1.8.0
Nine folders added, and the toolchain moves to Lean v4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (Mathlib tag
v4.33.1). The files of version 1.7.0 are unchanged except README.md, CHANGELOG.md, `lean-toolchain`, `lakefile.toml`,
`ci/audit_check.py`, `ci/check_build.sh`, `ci/warning_baseline.tsv`, the build workflow and SHA256SUMS. The build
workflow builds the new folders and runs their nine audit files (`AxiomAudit.lean` of CenteredCodimTwo, StripErasure
and TwoRowOrder, `AxiomAuditRelease.lean` of the other six);
its time limits are raised from 55 to 90 minutes for the build step and from 65 to 100 for the job.
- `SpinorValue/`: the flat pure spinor; the largest least share over the even pure spinors of `Fin n` is
  1/2^(n − 1), over ℝ and over ℂ.
- `CenteredCodimTwo/`: centered real r × n Parseval frames with n = r + 2; the largest least squared minor is
  12/(n²(n² − 1)), reached exactly at equally spaced points, with a unique optimum; the bound with one enlarged gap.
- `StripErasure/`: worst-case erasures of real Parseval frames compared with thin slabs through points of the unit
  cube, and the ceiling 32 k³ s³/n³.
- `RealFlagThree/`: the largest least extremal coordinate on the real full flags of ℝ³ is 1/16; its maximizers.
- `TwoRowOrder/`: 2/n³ ≤ M_C(2,n) ≤ 16(n − 1)/n⁴ for every n ≥ 2.
- `FriedmanSaddle/`: an explicit saddle point of the likelihood function of the squared Grassmannian at d = 3, n = 6.
- `FlagThree/`: the largest least extremal coordinate on the complex full flags of ℂ³ is 1/9; its maximizers.
- `CenteredTwoRow/`: the power-of-two law for centered real 2 × n Parseval frames.
- `SimplexRecursion/`: the lower endpoints of the complex rank-r frame window for r = 4, …, 9, CONDITIONAL on five pen
  inputs that are hypotheses, not proved in Lean.
- Nine pinned statement files are added, one `Statement.lean` per new folder (thirty-one in total). Their statements
  keep a `sorry` placeholder, as those of Frames36 and FramesTau do.

## 1.7.0
Three folders added; the files of version 1.6.0 are unchanged except README.md, CHANGELOG.md, `lakefile.toml`,
`ci/audit_check.py`, `ci/check_build.sh`, `ci/warning_baseline.tsv`, the build workflow and SHA256SUMS. The build
workflow builds the new folders and runs their five audit files; its time limits are unchanged (55 minutes for the build
step, 65 for the job).
- `BalanceLaw/`: the balance law for the least squared maximal minor on Parseval frames (real or complex), in the
  direction "a local maximizer with positive least minor is balanced" (the converse is not formalized), on all Parseval
  frames and, in a weaker form, on the closed slice (the all-ones vector in the row space); the idempotence of the
  oblique projections, the leverage identity at a balance with positive least minor, the complementary projections, and the identity "the
  minor-weighted sum of all oblique projections is F* F".
- `TieCount/`: lower bounds for the number of weighted ties in a balance of a Parseval frame with positive least minor
  (the leaf lemma, the free bound, its complementary form, the closed bound), under the conditions on r and n given in
  the statement file (r ≥ 2 for the leaf lemma and the free bound, r ≥ 1 and n ≥ r + 2 for the complementary form,
  2 ≤ r < n for the closed bound); for real frames with two rows and n ≥ 3, every local maximizer with positive least
  minor has the value (4/n²) sin²(π/n) and exactly n ties; a balanced real 2 × n Parseval frame with positive least
  minor (n ≥ 3) has that value and n ties; and every real 2 × n Parseval frame (n ≥ 2) has least minor at most that
  value.
- `BalanceRankThree/`: balance is not sufficient at real rank three. An explicit real 3 × 6 frame with integer
  entries has no vanishing minor, least share 1/72 (least squared minor divided by det(F F*)) and exactly the six
  cyclically consecutive column triples as ties; it is balanced with weight 1/6 on each of them and has no other
  balancing weights; a second integer frame has the larger least share 149769/5639752. The least share and the
  balance condition are invariant under F ↦ G F (G and F F* invertible) and agree with the least squared minor and
  balance on Parseval frames, and every F with F F* invertible has a Parseval normalization; hence a balanced real
  Parseval 3 × 6 frame, with positive weight on every tie and unique weights, need not be a global maximizer. The
  strict local maximality of the first frame is not formalized. Eleven theorems are released and tied; the checks
  of which hypotheses are needed (`Hypotheses.lean`, `Controls.lean`) are proved and audited in the tree, but not
  released and not tied.
- Four pinned statement files are added, `BalanceLaw/Statement.lean`, `TieCount/Statement.lean`,
  `TieCount/RankTwoStatement.lean` and `BalanceRankThree/Statement.lean` (twenty-two in total). Their statements keep a `sorry` placeholder, as those of
  Frames36 and FramesTau do; each released theorem is tied to its pinned statement by `rfl` on its type.

## 1.6.0
Two folders added; the files of version 1.5.0 are unchanged except README.md, CHANGELOG.md, `lakefile.toml`,
`ci/audit_check.py`, `ci/warning_baseline.tsv` (the linter warnings of Antiprism8), the build workflow and
SHA256SUMS. The build workflow builds the new folders and now also runs `Symmetry2n/Audit.lean` in the axiom audit
(it prints the four Theorem A names of Symmetry2n, as `Symmetry2n/AxiomAudit.lean` does); its time limits are
unchanged (55 minutes for the build step, 65 for the job).
- `Antiprism8/`: the square-antiprism frame of "Attainment at eight" (10.5281/zenodo.25130776) is Parseval with
  every squared 2 × 2 minor at least (4 − √2)/112, so M_C(2,8) ≥ (4 − √2)/112, a direct proof of the lower bound of
  `Eight/`. The equality is proved outside Lean and is not formalized.
- `Transfer38/`: M_C(d,n) = M_C(n − d,n); M_C(5,8) = M_C(3,8); the second-moment bound 1/48 and its equality case
  for complex 5 × 8 Parseval frames; ρ_C(d,n) ≤ ρ_C(3,8) for n ≥ 9 and 3 ≤ d ≤ n − 3, and for (d,n) = (5,8); and
  Theorem B of "A shared row and a sharper determinant bound" (10.5281/zenodo.25221427) from its Theorem A, which
  is a hypothesis here.
- Two new pinned statement files, `Antiprism8/Statement.lean` and `Transfer38/Statement.lean` (eighteen in total).

## 1.5.0
Two folders added; the files of version 1.4.0 are unchanged except README.md, CHANGELOG.md, `lakefile.toml`,
`ci/audit_check.py`, the build workflow and
SHA256SUMS. The build workflow builds the new folders; its time limits are unchanged (55 minutes for the build step,
65 for the job).
- `DeletionMono/`: for every d ≥ 1 and n ≥ d + 2, C(n,d) · M_C(d,n) ≤ C(n − 1,d) · M_C(d,n − 1), that is,
  ρ_C(d,n) ≤ ρ_C(d,n − 1), with the pointwise form `deletion_floor` (delete a column of largest norm and whiten).
- `TwoRowLower/`: the lower bounds M_C(2,7) ≥ 1/(25 + 2√5) and M_C(2,9) ≥ 1/(4(1 + R) + 16(2 + √2/2)), where R > 1
  is the unique real root of (R − 1)⁴ = 2R² (also proved), the bounds of the two-row paper (10.5281/zenodo.25075730).
  Optimality is not formalized.
- Two new pinned statement files, `DeletionMono/Statement.lean` and `TwoRowLower/Statement.lean` (sixteen in total).

## 1.4.0
Five folders added; the files of version 1.3.0 are unchanged except README.md, CHANGELOG.md, `lakefile.toml`,
`ci/audit_check.py`, `ci/warning_baseline.tsv` (the linter warnings of the new folders), the build workflow and
SHA256SUMS. The build workflow builds the new folders and allows 55 minutes for the build step and 65 for
the job (was 15 and 23).
- `Eight/` (with `Strict37/`): Eight/ proves (4 − √2)/112 ≤ M_C(2,8) < 753/31250 (improving the v1.3.0 upper bound
  137/5684), and that (4 − √2)/112 is the largest least squared minor among two-row Parseval frames whose minimizing
  pairs contain the square of an eight-cycle (`contact_maximum`). It also proves that M_C(2,8) = (4 − √2)/112 holds if
  and only if some optimal frame has this contact pattern (`global_iff`). The equality M_C(2,8) = (4 − √2)/112 itself
  is proved with computer assistance outside Lean (10.5281/zenodo.25130775) and is not formalized here. `Strict37/`
  proves that every M_C(d,n) is attained.
- `Symmetry2n/`: Symmetry2n/ formalizes Theorem A of 'Symmetry orbits of optimal complex two-row Parseval frames'
  (10.5281/zenodo.25218340): for n ≥ 3 the full orthogonal symmetry group of the Bloch directions of any maximizer has
  at most 120 elements, contains no rotation of order twelve or more, and has at least ⌈n/120⌉ (and at most n) site
  orbits. The statement that the icosahedron attains the bound 120 is not formalized.
- `SharpMoment38/`: SharpMoment38/ proves that every complex Parseval frame with 3 rows and 8 columns has
  Σ_{|T|=3} |det Φ_T|⁴ ≥ 1/48, that the minimum 1/48 is attained, and that, among such frames, equality holds exactly
  for whitened deletions of a SIC in ℂ³ (up to a unitary and the order of the columns). It also proves that the minimum
  over 3 × 9 Parseval frames is 1/72. The computer-assisted Theorem 2 of the source paper is not formalized.
  The source paper is "A sharp moment bound for eight complex columns" by Ethan Hendren (version 1.0, DOI 10.5281/zenodo.25239235; all versions: 10.5281/zenodo.25239234).
- `SharpMoment39/`: SharpMoment39/ proves that a complex Parseval frame with 3 rows and 9 columns has
  Σ_{|T|=3} |det Φ_T|⁴ = 1/72 exactly when its columns are 1/√3 times a SIC in ℂ³, up to one unitary common to all
  columns, and that such frames exist; and that for every n ≥ 10, every complex Parseval frame with 3 rows and
  n columns has C(n,3) · Σ_{|T|=3} |det Φ_T|⁴ > 7/6.
- Four new pinned statement files, `Eight/Statement.lean`, `Symmetry2n/Statement.lean`,
  `SharpMoment38/Statement.lean` and `SharpMoment39/Statement.lean` (fourteen in total).

## 1.3.0
One folder added; the files of version 1.2.0 are unchanged except README.md, CHANGELOG.md, `Frames37/README.md`,
`lakefile.toml`, `ci/audit_check.py`, the build workflow and SHA256SUMS.
- `TwoRow/`: complex 2 × n Parseval frames. M_C(2,n) = 1, 1/3, 1/6, 1/18 and (5 − √5)/360 for n = 2, 3, 4, 6 and 12,
  with attaining frames; bounds (4 − √2)/112 ≤ M_C(2,8) ≤ 137/5684 and (5 − √5)/300 ≤ M_C(2,11) ≤ 36/3685; at every
  optimal 2 × 6 and 2 × 12 frame, the column norms and the number of columns at each squared determinant from every
  column. The sharp value at n = 8 and a classification of the optimal frames are not formalized.
- One new pinned statement file, `TwoRow/Statement.lean` (ten in total).
- README.md and `Frames37/README.md`: the upper bound M_C(3,7) ≤ 1/49 is now proved with computer
  assistance (DOI 10.5281/zenodo.25125524); it is not formalized here. The Lean files of Frames37 are
  unchanged and prove the lower bound M_C(3,7) ≥ 1/49.

## 1.2.0
Twelve folders added since 1.0.0; the files of version 1.0.0 are unchanged except README.md, NOTICE,
`lakefile.toml`, `ci/audit_check.py`, the build workflow and SHA256SUMS.
- `Frames37/`: the (7,3) equiangular tight frame attains 1/49, so M_C(3,7) ≥ 1/49 (the upper bound is open).
- `RectangularCB/`: rectangular Cauchy–Binet over a commutative ring; the 3 × 6 identity of Frames36 derived from it.
  `RectangularCB/Determinant.lean` adapts code from Mathlib and carries a modification notice (Apache-2.0, see NOTICE).
- `FramesCeiling/` (with `FramesCeiling/Real/`): the five-sixths ceiling C(n,d) · m(F) ≤ 5/6 over ℂ and ℝ, in its
  pointwise, floor and supremum forms (Theorem 4.1 of the paper cited in README.md).
- `BaseFive/`, `DualFive/`: M_C(2,5) = 1/12 and M_C(3,5) = 1/12.
- `Uniqueness/`: two unbiased bases attain m = 1/24 and the bound on τ; equal norms and the link matching at every
  optimizer. Uniqueness itself (Theorem 3.2) is not formalized.
- `Local37/`: a local statement at the (7,3) ETF, conditional on the hypothesis `Local37.ChartCertificate`, which is
  not proved in this library.
- `ETF6/`: the complex (6,3) ETFs (Proposition 5.2).
- `Unbiased/`, `Five/`: two unbiased bases in dimensions 2 to 5 (Proposition 6.1, the values) and the classification
  of complex Hadamard matrices of order 5.
- `PrimeFourier/`: the quadratic-residue frames and the Paley value (Proposition 6.2).
- `Paley/`: the census of the Paley (8,4) ETF (Proposition 6.3).
- Nine pinned statement files (seven new: Frames37, RectangularCB, FramesCeiling, FramesCeiling/Real, BaseFive,
  DualFive, and Local37 with the hypothesis of its conditional theorem). README.md: what is proved in Lean and what on
  paper only, and the "declaration uses `sorry`" warnings of the two pinned statements of version 1.0.0 explained.

## 1.0.0
- `Frames36/`: M_C(3,6) = 1/24.
- `FramesTau/`: max τ = 1/2 − 1/√6 over complex 3 × 6 Parseval frames.
