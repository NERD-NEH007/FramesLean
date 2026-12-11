# RectangularCB: rectangular Cauchy–Binet

For a k × n matrix A and an n × k matrix B over a commutative ring R,

  det(A B) = Σ over k-element column sets s of det(A restricted to the columns s) · det(B restricted to the rows s).

The column index type is any finite linearly ordered type; each set s is read in increasing order. For a complex
k × n matrix F with B = F*, this gives Σ_s |det F_s|² = det(F F*), and Σ_s |det F_s|² = 1 when F is Parseval.

Machine-checked, for every k:
- `RectangularCB.det_mul`: the formula above.
- `RectangularCB.sum_normSq`: the complex squared-minor identity, in the orientation and coercion of Frames36.
- `RectangularCB.sum_normSq_parseval`: its Parseval form.
- `RectangularCB.cauchyBinet36`: the 3 × 6 identity of Frames36, derived from `det_mul`. Its type is definitionally
  the type of the pinned `Frames36.cauchyBinet` (`rfl`). `Frames36/` itself is unchanged.

`RectangularCB/Statement.lean` (its sha256 is in SHA256SUMS) states the three general theorems as propositions
(`DetMul`, `SumNormSq`, `ParsevalSum`); it contains no `sorry`. `Check36.lean` ties each theorem to its proposition by
`rfl` on its type.

## Notes
- The proof expands the determinant over injections from the k rows into the columns and groups each injection by its
  image and the permutation of its increasing enumeration.
- `Determinant.lean` adapts code from Mathlib and keeps its copyright header (see NOTICE).

## Modules
`Index` (the k-element column sets and their increasing enumeration), `Statement`, `Determinant` (`det_mul`),
`Complex` (the complex corollaries), `Check36` (the 3 × 6 specialization and the `rfl` ties), `AxiomAudit`.
