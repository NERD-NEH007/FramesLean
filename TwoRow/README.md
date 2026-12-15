# TwoRow: complex two-row Parseval frames

For a complex 2 × n matrix F with F F* = I (a Parseval frame), m(F) is the least squared modulus of its 2 × 2 minors,
and M_C(2,n) is the supremum of m over all such F. In Lean this is `FramesCeiling.M ℂ 2 n` of the pinned
`FramesCeiling/Statement.lean`. All values below are of **squared** minors.

## Sources
The values, the attaining frames and the bounds are those of the paper "Optimal two-row complex Parseval frames
and a weighted Tammes problem" by Ethan Hendren (all versions: DOI 10.5281/zenodo.25075730; version 1.1: 10.5281/zenodo.25218273). What
equality forces at n = 6 and n = 12 is from Section 6 of "Symmetry orbits of optimal complex two-row Parseval
frames" by Ethan Hendren (all versions: DOI 10.5281/zenodo.25132010; version 1.1: 10.5281/zenodo.25218340).

## Results

| n | Machine-checked | Released theorems (`TwoRow.Release.*`) |
|---|---|---|
| 2 | M_C(2,2) = 1 | `M_two` |
| 3 | M_C(2,3) = 1/3 | `M_three` |
| 4 | M_C(2,4) = 1/6 | `M_four` |
| 6 | M_C(2,6) = 1/18, every frame has m ≤ 1/18, and a frame with equal column norms attains it | `M_six`, `six_pointwise`, `six_attained` |
| 8 | (4 − √2)/112 ≤ M_C(2,8) ≤ 137/5684 | `eight_lower`, `eight_upper` |
| 11 | (5 − √5)/300 ≤ M_C(2,11) ≤ 36/3685 | `eleven_lower`, `eleven_upper` |
| 12 | M_C(2,12) = (5 − √5)/360, every frame has m ≤ (5 − √5)/360, and a frame with equal column norms attains it | `M_twelve`, `twelve_pointwise`, `twelve_attained` |

The attaining frames come from the octahedron (n = 6) and the icosahedron (n = 12). The lower bound at n = 8 comes
from the square antiprism with equal weights. The lower bound at n = 11 deletes one column of the icosahedral frame
and makes the rest Parseval again. The upper bounds at 8 and 11 come from polynomial inequalities only. They are not
the best bounds known. The sharp value at n = 8 is proved with computer assistance outside Lean, in "Eight complex Parseval columns and the
square antiprism" by Ethan Hendren (all versions: DOI 10.5281/zenodo.25130775). It is not formalized here.

## What equality forces
`six_counts` and `twelve_counts` hold for **every** frame with m(F) equal to the optimum. Fix any column i and count
the columns j by the squared determinant of columns i and j:

| n | Squared norm of every column | Squared determinant | Number of columns |
|---|---|---|---|
| 6 | 1/3 | 1/18 | 4 |
| 6 | 1/3 | 1/9 | 1 |
| 12 | 1/6 | (5 − √5)/360 | 5 |
| 12 | 1/6 | (5 + √5)/360 | 5 |
| 12 | 1/6 | 1/36 | 1 |

`TwoRow.six_rigidity` and `TwoRow.twelve_rigidity` give the geometry behind these counts. That covers the norm of
each column, the possible inner products of the columns' Bloch directions, the number of nearest neighbors and the
single antipode. A classification of the optimal frames up to symmetry is not formalized.

## Pinned statements
`TwoRow/Statement.lean` (its sha256 is in SHA256SUMS) states each released theorem as a proposition, using only the
definitions of `FramesCeiling/Statement.lean` and two auxiliary definitions written out in the file. The first,
`colEnergy`, is the squared norm of a column. The second, `count`, is the number of columns j at a given squared
determinant from column i. The file contains no `sorry`. `TwoRow/Release.lean` ties each released theorem to its
proposition by `rfl` on its type.

## Modules
1. `Sphere`, `Bloch`, `Lift`: a column (a, b) with weight w = |a|² + |b|² corresponds to a real unit vector p, and the
   squared determinant of columns i and j is wᵢ wⱼ (1 − pᵢ · pⱼ)/2. Parseval means total weight 2 and weighted
   centroid zero.
2. `Kernels`, `Bounds`: two centered kernels written as sums of products of explicit polynomial features, and the
   double-sum bounds at n = 6 and n = 12. These bounds do not assume equal weights.
3. `Antipodal`, `Witnesses`, `Optima`: the octahedral and icosahedral frames, and the exact values at 6 and 12.
   `Small`, `Antiprism`, `Additional`: the values at 2, 3 and 4 and the bounds at 8 and 11.
4. `Null`, `Equality`, `Census`, `Rigidity`, `Multiplicities`: the equality case at 6 and 12.
5. `Statement`, `Release`, `AxiomAudit`: the pinned statements, the released theorems and the axiom audit.
