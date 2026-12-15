# Symmetry2n: the symmetry group of an optimal complex two-row Parseval frame

Symmetry2n/ formalizes Theorem A of 'Symmetry orbits of optimal complex two-row Parseval frames'
(10.5281/zenodo.25218340): for n ≥ 3 the full orthogonal symmetry group of the Bloch directions of any maximizer has
at most 120 elements, contains no rotation of order twelve or more, and has at least ⌈n/120⌉ (and at most n) site
orbits. The statement that the icosahedron attains the bound 120 is not formalized.

## Definitions (`Symmetry2n/Statement.lean`, pinned)
A maximizer (`IsMaximizer`) is a complex 2 × n matrix F with F F* = I whose least squared 2 × 2 minor (`minMinorSq`)
is the largest over all such matrices. Its Bloch directions (`blochSet`) are the points of the sphere S² that
correspond to the lines spanned by its nonzero columns (`blochVec`). G (`symmetrySet`) is the set of all orthogonal
3 × 3 matrices, reflections included, that map this set onto itself; the site orbits (`siteOrbits`) are the images of
one Bloch direction under all of G.

## Released theorems (`Symmetry2n.Release.*`)

| Theorem | Statement (for n ≥ 3 and every maximizer F) |
|---|---|
| `theoremA_groupBound` | G has at most 120 elements (as an extended cardinal, so G is finite) |
| `theoremA_noLargeRotation` | every rotation in G has finite order, and that order is less than 12 |
| `theoremA_orbitBound` | ⌈n/120⌉ ≤ number of site orbits ≤ n |
| `maximizerExists` | a maximizer exists for every n ≥ 2 |

The bound on the rotation subgroup is proved by counting the poles of its rotations; the classification of the finite
rotation groups is not used.
