# Frames37: M_C(3,7) ≥ 1/49 (the upper bound is proved with computer assistance outside Lean)

For a complex 3 × 7 matrix G and columns a < b < c, N(G; a, b, c) = |det G_abc|² is the squared modulus of the 3 × 3
minor on those columns; there are 35 such triples. M_C(3,7) is the supremum of min N over all Parseval frames
G G* = I. The conventions are those of `Frames36/Statement.lean`, with 7 columns instead of 6.

The frame F has rows 1, 2 and 4 of the 7-point Fourier matrix, scaled by 1/√7: F(i, j) = e^{2πi r_i j / 7} / √7 with
(r_1, r_2, r_3) = (1, 2, 4). It is an equiangular tight frame of 7 vectors in ℂ³.

Machine-checked: F is Parseval, its least squared minor is 1/49, and so M_C(3,7) ≥ 1/49. Only this lower bound is
established here. The upper bound M_C(3,7) ≤ 1/49 is proved with computer assistance in
"Erasure-robust Parseval frames with seven vectors — The sharp determinant bound in complex dimension three" by Ethan Hendren (all versions: DOI 10.5281/zenodo.25125524).
It is not formalized here, and this library does not claim M_C(3,7) = 1/49.

## The released theorems (`Frames37.Release.*`)
- `attainment`: F F* = I and min N(F) = 1/49 (the headline).
- `F_parseval`: F F* = I.
- `F_ge`: N(F; a, b, c) ≥ 1/49 for all 35 triples.
- `F_sum`: Σ N(F) = 1.
- `MC37_nonempty`, `MC37_bddAbove`: the set of attained minima is nonempty and bounded above.
- `MC37_lower`: 1/49 ≤ M_C(3,7).

`Frames37/Statement.lean` (its sha256 is in SHA256SUMS) states each released theorem as a proposition; it contains no
`sorry`. Each released theorem except `MC37_nonempty` is tied to its proposition by `rfl` on its type
(`Release.lean`); `MC37_nonempty` is tied by `rfl` to `Frames37.MC37_nonempty`.

## Also checked
- `multiplicities`, `value_classes`: 21 of the 35 minors equal 1/49 and 14 equal 2/49.
- `fano_incidence`, `cycle_lines`, `class_counts`: the 14 triples with N = 2/49 are the translates of {0, 1, 3} and of
  {0, 2, 3}, two seven-line Fano systems.
- `equal_norm`, `equiangular`: the Gram matrix of F has constant diagonal and constant off-diagonal modulus.

## Modules
`Statement` (definitions and the released propositions), `Fourier` (orthogonality of the rows, Parseval), `Triples`
(the cyclic triples and the Fano systems), `Gram` (the Gram entries from the two quadratic periods), `ETF`, `Minors`
(the two possible squared minors), `Attainment`, `Optimum` (nonempty, bounded, the lower bound), `Release`,
`AxiomAudit`.
