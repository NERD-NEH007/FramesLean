# SharpMoment38: the second moment of the 3 × 3 minors of a complex 3 × 8 Parseval frame

For a complex 3 × n matrix Φ with Φ Φ* = I and a set T of three columns, Φ_T is the 3 × 3 submatrix on T.

SharpMoment38/ proves that every complex Parseval frame with 3 rows and 8 columns has Σ_{|T|=3} |det Φ_T|⁴ ≥ 1/48,
that the minimum 1/48 is attained, and that, among such frames, equality holds exactly for whitened deletions of a
SIC in ℂ³ (up to a unitary and the order of the columns). It also proves that the minimum over 3 × 9 Parseval frames
is 1/72. The computer-assisted Theorem 2 of the source paper is not formalized.

The source paper is "A sharp moment bound for eight complex columns" by Ethan Hendren (version 1.0, DOI 10.5281/zenodo.25239235; all versions: 10.5281/zenodo.25239234).

## In words
For a complex 3 × n matrix Φ with Φ Φ* = I (a Parseval frame) and a set T of three columns, let q_T = |det Φ_T|².
SharpMoment38/ proves that every complex Parseval frame with 3 rows and 8 columns has Σ_{|T|=3} q_T² ≥ 1/48, and
that the value 1/48 is attained. Among these frames, equality holds exactly when the columns of Φ are the images, under
one 3 × 3 matrix, of eight of the nine vectors of a SIC in ℂ³ (nine unit vectors with all pairwise squared inner
products 1/4), in any order (`sharpMomentEquality`). For a Parseval frame that matrix is the whitening map of those
eight vectors, up to a unitary. It also proves that the least value of Σ_{|T|=3} q_T² over complex Parseval frames
with 3 rows and 9 columns is 1/72 (`momentNineMin`).

## Definitions (`SharpMoment38/Statement.lean`, pinned)
`qT Φ T` is |det Φ_T|² for |T| = 3 (columns in increasing order) and `moment2 Φ` is the sum of `qT Φ T ^ 2` over all
three-element sets T. A SIC (`IsSIC`) is nine unit vectors in ℂ³ with all pairwise squared inner products 1/4.
`IsWhitenedSICDeletion Φ` says that the columns of Φ are the images, under one 3 × 3 matrix A, of eight of the nine
vectors of a SIC, in any order; for a Parseval Φ, A is the whitening map of those eight vectors, up to a unitary.

## Released theorems (`SharpMoment38.Release.*`)

| Theorem | Statement |
|---|---|
| `sharpMomentLowerBound` | every complex 3 × 8 Parseval frame has Σ_{|T|=3} q_T² ≥ 1/48 |
| `sharpMomentMin` | 1/48 is the least value of Σ_{|T|=3} q_T² over complex 3 × 8 Parseval frames |
| `sharpMomentEquality` | a complex 3 × 8 Parseval frame has Σ_{|T|=3} q_T² = 1/48 if and only if it is a whitened deletion of a SIC |
| `whitenedSICDeletion_attains` | an explicit whitened deletion of a SIC is Parseval and attains 1/48 |
| `momentNineMin` | 1/72 is the least value of Σ_{|T|=3} q_T² over complex 3 × 9 Parseval frames |

`SharpMoment38/Axioms.lean` also unfolds each pinned statement by `rfl`.
