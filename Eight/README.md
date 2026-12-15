# Eight: complex two-row Parseval frames with eight columns

For a complex 2 × 8 matrix F with F F* = I, m(F) is the least squared modulus of its 2 × 2 minors and M_C(2,8) is the
supremum of m (`FramesCeiling.M ℂ 2 8` of the pinned `FramesCeiling/Statement.lean`).

Eight/ proves (4 − √2)/112 ≤ M_C(2,8) < 753/31250 (improving the v1.3.0 upper bound 137/5684), and that
(4 − √2)/112 is the largest least squared minor among two-row Parseval frames whose minimizing pairs contain the
square of an eight-cycle (`contact_maximum`). It also proves that M_C(2,8) = (4 − √2)/112 holds if and only if some
optimal frame has this contact pattern (`global_iff`). The equality M_C(2,8) = (4 − √2)/112 itself is proved with
computer assistance outside Lean (10.5281/zenodo.25130775) and is not formalized here.

## Released theorems (`Eight.Release.*`, pinned in `Eight/Statement.lean`)

| Theorem | Statement |
|---|---|
| `global_bounds` | (4 − √2)/112 ≤ M_C(2,8) < 753/31250 |
| `strict_improvement` | 753/31250 < 137/5684 |
| `contact_maximum` | (4 − √2)/112 is the greatest floor of a Parseval frame with the contact pattern at its floor |
| `global_iff` | M_C(2,8) = (4 − √2)/112 if and only if some optimal frame has the contact pattern at the optimum |
| `reduction` | if M_C(2,8) > (4 − √2)/112, some optimal frame has (4 − √2)/112 < m < 753/31250 and does not have the pattern |
| `M_attained` | for all d ≤ n, some complex d × n Parseval frame attains M_C(d,n) (proved in `Strict37/Compact.lean`) |

The contact pattern (`Eight.Statement.Pattern`): for some ordering σ of the eight columns, the squared minors of
columns σ(i), σ(i + 1) and of columns σ(i), σ(i + 2) (indices mod 8) all equal m.

The modules of this folder also prove conditional statements (for example `Eight.Checker.sharp_of_certificates`), whose
hypotheses are stated in their types. They are not released results.
