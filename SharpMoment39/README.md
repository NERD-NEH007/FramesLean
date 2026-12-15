# SharpMoment39: the equality case at 3 × 9 and a strict bound for n ≥ 10

For a complex 3 × n matrix Φ with Φ Φ* = I and a set T of three columns, Φ_T is the 3 × 3 submatrix on T.

SharpMoment39/ proves that a complex Parseval frame with 3 rows and 9 columns has Σ_{|T|=3} |det Φ_T|⁴ = 1/72, the
minimum proved in SharpMoment38/, exactly when its columns are 1/√3 times a SIC in ℂ³, up to one unitary common to all
columns, and that such frames exist. It also proves that for every n ≥ 10, every complex Parseval frame with 3 rows and
n columns has C(n,3) · Σ_{|T|=3} |det Φ_T|⁴ > 7/6; the value 7/6 is attained at n = 8 and n = 9. The minimum for
n ≥ 10 is not determined here.

## In words
Let q_T = |det Φ_T|². By the Cauchy–Binet formula Σ_{|T|=3} q_T = 1 for a Parseval frame, so C(n,3) · Σ_{|T|=3} q_T²
is the second moment of the q_T divided by its value 1/C(n,3) when all q_T are equal. SharpMoment38/ shows that this
normalized moment has least value 7/6 for n = 8 (56/48) and for n = 9 (84/72). SharpMoment39/ shows that at n = 9 the
least value is reached exactly by the frames whose nine columns are U v_j / √3 for a SIC v_1, …, v_9 in ℂ³ (nine
unit vectors with all pairwise squared inner products 1/4) and one unitary U (`momentNineEquality`), and that for
every n ≥ 10 the normalized moment is larger than 7/6 (`momentTenStrict`).

## Definitions (`SharpMoment39/Statement.lean`, pinned)
`qT`, `moment2`, `IsParseval` and `IsSIC` are those of `SharpMoment38/Statement.lean`. `IsScaledSIC Φ` says that the
nine columns of Φ are (1/√3) U v_j for a SIC v in ℂ³ and one 3 × 3 unitary U. `Jnorm Φ` is C(n,3) · `moment2 Φ`.

## Released theorems (`SharpMoment39.Release.*`)

| Theorem | Statement |
|---|---|
| `momentNineEquality` | a complex 3 × 9 Parseval frame has Σ_{|T|=3} q_T² = 1/72 if and only if it is a scaled SIC |
| `momentTenStrict` | for every n ≥ 10, every complex 3 × n Parseval frame has C(n,3) · Σ_{|T|=3} q_T² > 7/6 |
| `scaledSIC_attains` | some complex 3 × 9 Parseval frame is a scaled SIC with Σ_{|T|=3} q_T² = 1/72 |

## Proof outline
- `Deletion.lean`: deleting one column of a Parseval frame and whitening the rest gives a Parseval frame with one
  column fewer; the deleted moments sum to a fixed multiple of the full one, so a bound for N columns gives a bound
  for N + 1 columns, with what equality forces.
- `NineEq.lean`: the equality case at n = 9, from the equality case of SharpMoment38/ at n = 8.
- `Gerzon.lean`: there are no ten vectors x_1, …, x_10 in ℂ³ with equal squared norms a and equal squared inner
  products |⟨x_i, x_j⟩|² = b < a² for i ≠ j.
- `Ten.lean`: the strict bound at n = 10 (equality would give ten such vectors) and, by induction, for all n ≥ 10.

`SharpMoment39/Axioms.lean` also unfolds each pinned statement by `rfl` and ties each theorem to it.
