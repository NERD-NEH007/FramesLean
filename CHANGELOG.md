# Changelog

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
