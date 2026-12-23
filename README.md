# FramesLean

Machine-checked results on frames, in Lean 4 with Mathlib. The library grows by one folder per result. A result enters
the library only after an independent source read and a clean rebuild from scratch.

Library DOI (all versions): 10.5281/zenodo.24987008. Latest version 1.7.0: 10.5281/zenodo.25551615. Earlier
versions: 1.6.0, 10.5281/zenodo.25314307; 1.5.0, 10.5281/zenodo.25253090; 1.4.0, 10.5281/zenodo.25242923; 1.3.0, 10.5281/zenodo.25222931; 1.2.0, 10.5281/zenodo.25075503; 1.0.0, 10.5281/zenodo.24987009. CHANGELOG.md lists what each version
added.

Most results are from the paper "Erasure-robust Parseval frames: exact max–min minors and the optimality of unbiased
bases", DOI 10.5281/zenodo.24987005; theorem numbers below are those of that version of the paper. The two-row
results (`TwoRow/`) are from the paper "Optimal two-row complex Parseval frames and a weighted Tammes problem"
(10.5281/zenodo.25075730) and, for what equality forces at n = 6 and n = 12, Section 6 of "Symmetry orbits of
optimal complex two-row Parseval frames" (10.5281/zenodo.25132010). The balance law, the tie bounds and the
rank-three example (`BalanceLaw/`, `TieCount/`, `BalanceRankThree/`) are from the paper "A balance law for max–min
minors of Parseval frames" (10.5281/zenodo.25551669). A frame here is a
complex (or real) d × n matrix F with F F* = I (a Parseval frame); m(F) is the least squared modulus of its d × d
minors, M(d,n) the supremum of m over all such F, and ρ(d,n) = C(n,d) · M(d,n).

## Results

| Result | Lean (folder, pinned statement) | What is machine-checked | Axioms of the released theorems |
|---|---|---|---|
| M_C(3,6) = 1/24 | `Frames36/`, `Frames36/Statement.lean` | The 1/24 bound (24 · min ≤ Σ over the 20 triples, for every complex 3 × 6 matrix), the two-MUB attainment, the 3 × 6 Cauchy–Binet identity and M_C(3,6) = 1/24 (Theorem 3.1) | propext, Classical.choice, Quot.sound |
| max τ = 1/2 − 1/√6 | `FramesTau/`, `FramesTau/Statement.lean` | The bound τ(F) ≤ 1/2 − 1/√6 for every complex 3 × 6 Parseval frame, and its attainment by two MUBs (Theorem 5.5, the bound) | propext, Classical.choice, Quot.sound |
| M_C(3,7) ≥ 1/49 (the upper bound is proved with computer assistance outside Lean) | `Frames37/`, `Frames37/Statement.lean` | The (7,3) equiangular tight frame (rows 1, 2, 4 of the 7-point Fourier matrix, scaled by 1/√7) is Parseval and its least squared 3 × 3 minor is 1/49 (21 minors equal 1/49 and 14 equal 2/49); hence M_C(3,7) ≥ 1/49 | propext, Classical.choice, Quot.sound |
| Rectangular Cauchy–Binet | `RectangularCB/`, `RectangularCB/Statement.lean` | det(A B) = Σ over k-element column sets s of det A_s · det B_s, for A a k × n and B an n × k matrix over any commutative ring; the complex squared-minor corollary; the 3 × 6 identity of Frames36 derived from it | propext, Classical.choice, Quot.sound |
| The five-sixths ceiling | `FramesCeiling/` (with `FramesCeiling/Real/`), `FramesCeiling/Statement.lean`, `FramesCeiling/Real/Statement.lean` | C(n,d) · m(F) ≤ 5/6 for every Parseval frame F with d ≥ 2, n − d ≥ 2 and n ≥ 5, over ℂ and over ℝ, in three forms: pointwise, for feasible floors, and for the supremum ρ(d,n) ≤ 5/6 (Theorem 4.1, first sentence) | propext, Classical.choice, Quot.sound |
| M_C(2,5) = 1/12 | `BaseFive/`, `BaseFive/Statement.lean` | Every complex 2 × 5 Parseval frame has m ≤ 1/12; an explicit frame attains it; M_C(2,5) = 1/12 | propext, Classical.choice, Quot.sound |
| M_C(3,5) = 1/12 | `DualFive/`, `DualFive/Statement.lean` | Every complex 3 × 5 Parseval frame has m ≤ 1/12; some frame attains it; M_C(3,5) = 1/12 (Theorem 4.1) | propext, Classical.choice, Quot.sound |
| Two unbiased bases attain both optima | `Uniqueness/` (no separate statement file) | Every frame of the form in Theorem 3.2 is Parseval with m = 1/24 and τ = 1/2 − 1/√6; every frame with m = 1/24 has six equal column norms and the link matching of the proof of Theorem 3.2; equal norms and τ = 1/2 − 1/√6 give m = 1/24. Uniqueness itself is not formalized | propext, Classical.choice, Quot.sound |
| A local statement at the (7,3) ETF, conditional | `Local37/`, `Local37/Statement.lean` | Conditional on the hypothesis `Local37.ChartCertificate` (not proved here): every Parseval frame within chordal orbit distance 9/41 of the (7,3) ETF has m ≤ 1/49, with equality exactly on the orbit (compare Proposition 7.2) | propext, Classical.choice, Quot.sound; `Local37.ChartCertificate` is an explicit hypothesis, not an axiom |
| The (6,3) ETFs | `ETF6/` (no separate statement file) | Every complex (6,3) equiangular tight frame has m = (5 − √5)/100 and τ = 1/2 − 1/√5 (Proposition 5.2) | propext, Classical.choice, Quot.sound |
| Two unbiased bases in dimensions 2 to 5 | `Unbiased/` (no separate statement file) | For F = [I \| H]/√2 with H a unitary complex Hadamard matrix, the squared minors of F are the squared square subminors of H scaled by 2^(−d); for d = 2, 3, 4, 5 the minimum is 1/8, 1/24, 0 and (5 − √5)/1600 for every such H (Proposition 6.1, the values in (i) to (iv)) | propext, Classical.choice, Quot.sound |
| Complex Hadamard matrices of order 5 | `Five/` (no separate statement file) | Every 5 × 5 matrix with unimodular entries and orthogonal columns is u_i v_j z^(σ(i) τ(j)) for a primitive fifth root of unity z (Haagerup's classification, used in Proposition 6.1(iv)) | propext, Classical.choice, Quot.sound |
| The quadratic-residue frames | `PrimeFourier/` (no separate statement file) | Every square minor of the p × p Fourier matrix is nonzero (p prime); for p = 4k + 3 the residue-row frame has least squared minor p^(−(k+1)) = p^(−(p+1)/4), attained by every arithmetic progression; the bordered frame has half that minimum; the common ρ tends to 0 (Proposition 6.2) | propext, Classical.choice, Quot.sound |
| The Paley (8,4) ETF | `Paley/` (no separate statement file) | Every 4 × 8 frame with the Paley Gram matrix has 42 squared minors equal to 1/98 and 28 equal to 1/49; such a frame exists (Proposition 6.3, the census) | propext, Classical.choice, Quot.sound |
| Two-row frames: M_C(2,n) for n = 2, 3, 4, 6, 12; bounds for n = 8, 11 | `TwoRow/`, `TwoRow/Statement.lean` | M_C(2,2) = 1, M_C(2,3) = 1/3, M_C(2,4) = 1/6, M_C(2,6) = 1/18 and M_C(2,12) = (5 − √5)/360, with attaining frames; (4 − √2)/112 ≤ M_C(2,8) ≤ 137/5684 and (5 − √5)/300 ≤ M_C(2,11) ≤ 36/3685; at every optimal 2 × 6 and 2 × 12 frame, the column norms and the number of columns at each squared determinant from every column | propext, Classical.choice, Quot.sound |
| Eight columns: (4 − √2)/112 ≤ M_C(2,8) < 753/31250 | `Eight/` (with `Strict37/`), `Eight/Statement.lean` | The bounds; (4 − √2)/112 is the largest floor among frames whose minimizing pairs contain the square of an eight-cycle; M_C(2,8) = (4 − √2)/112 if and only if some optimal frame has this pattern; every M_C(d,n) is attained | propext, Classical.choice, Quot.sound |
| Symmetry of optimal two-row frames | `Symmetry2n/`, `Symmetry2n/Statement.lean` | For n ≥ 3 the full orthogonal symmetry group of the Bloch directions of every maximizer has at most 120 elements, no rotation of order twelve or more, and between ⌈n/120⌉ and n site orbits | propext, Classical.choice, Quot.sound |
| Second moment of 3 × 3 minors, 3 × 8 and 3 × 9 | `SharpMoment38/`, `SharpMoment38/Statement.lean` | Σ_{|T|=3} |det Φ_T|⁴ ≥ 1/48 for every complex 3 × 8 Parseval frame, with equality exactly for whitened deletions of a SIC in ℂ³; the minimum over 3 × 9 Parseval frames is 1/72 | propext, Classical.choice, Quot.sound |
| Equality at 3 × 9 and a strict bound for n ≥ 10 | `SharpMoment39/`, `SharpMoment39/Statement.lean` | A complex 3 × 9 Parseval frame has Σ_{|T|=3} |det Φ_T|⁴ = 1/72 exactly when its columns are 1/√3 times a SIC in ℂ³, up to one unitary; for every n ≥ 10, every complex 3 × n Parseval frame has C(n,3) · Σ_{|T|=3} |det Φ_T|⁴ > 7/6 | propext, Classical.choice, Quot.sound |
| Deleting a column: ρ_C(d,n) ≤ ρ_C(d,n − 1) | `DeletionMono/`, `DeletionMono/Statement.lean` | For all d ≥ 1 and n ≥ d + 2: if some complex d × n Parseval frame has every squared d × d minor at least t, then some complex d × (n − 1) Parseval frame has every squared minor at least t · n/(n − d); hence C(n,d) · M_C(d,n) ≤ C(n − 1,d) · M_C(d,n − 1) | propext, Classical.choice, Quot.sound |
| Two-row lower bounds at n = 7 and n = 9 | `TwoRowLower/`, `TwoRowLower/Statement.lean` | M_C(2,7) ≥ 1/(25 + 2√5); exactly one real R > 1 has (R − 1)⁴ = 2R², and M_C(2,9) ≥ 1/(4(1 + R) + 16(2 + √2/2)) for it. Lower bounds only; optimality is not formalized | propext, Classical.choice, Quot.sound |
| M_C(2,8) ≥ (4 − √2)/112 by the square antiprism | `Antiprism8/`, `Antiprism8/Statement.lean` | An explicit complex 2 × 8 frame (the square antiprism of the paper "Attainment at eight", 10.5281/zenodo.25130776) is Parseval and every squared 2 × 2 minor is at least (4 − √2)/112; hence M_C(2,8) ≥ (4 − √2)/112 (the lower bound of `Eight/`, proved directly) | propext, Classical.choice, Quot.sound |
| Complementation and the (d, n) transfer of the 3 × 8 results | `Transfer38/`, `Transfer38/Statement.lean` | M_C(d,n) = M_C(n − d,n); complex 3 × 8 and 5 × 8 Parseval frames are complementary (Naimark); the second moment Σ_{|S|=5} |det Φ_S|⁴ ≥ 1/48 for complex 5 × 8 Parseval frames, with minimum 1/48 and its equality case; ρ_C(d,n) ≤ ρ_C(3,8) for n ≥ 9 and 3 ≤ d ≤ n − 3, and for (d,n) = (5,8), also pointwise; Theorem B of "A shared row and a sharper determinant bound" from its Theorem A, which enters only as a hypothesis | propext, Classical.choice, Quot.sound |
| The balance law (necessity) | `BalanceLaw/`, `BalanceLaw/Statement.lean` | For real or complex r × n Parseval frames F (F F* = I): a local maximizer of the least squared r × r minor with positive least minor is balanced, that is, F* F (the orthogonal projection onto the row space) is a tie-weighted average of the oblique projections; on the closed slice (the all-ones vector in the row space) a local maximizer with positive least minor carries tie weights whose average fixes every row-space vector with coordinate sum 0; each oblique projection with an invertible minor is idempotent; at a balance with positive least minor the leverage (F* F)_ii is the weight of the ties through column i; complementary column sets of complementary frames give adjoint complementary projections (when the minor of F on its column set is invertible); the minor-weighted sum of all oblique projections is F* F. The converse (balance implies a local maximizer) is not formalized | propext, Classical.choice, Quot.sound |
| How few ties hold an optimum | `TieCount/`, `TieCount/Statement.lean`, `TieCount/RankTwoStatement.lean` | For real or complex r × n Parseval frames with positive least minor, at a balance: every column lies in a weighted tie (r ≥ 1); all leaves lie on one tie and there are at least (2n − r)/r weighted ties (r ≥ 2); there are at least (n + r)/(n − r) weighted ties (r ≥ 1, n ≥ r + 2). In the closed problem, tie weights satisfying the closed balance condition number at least 2(n − 1)/(2r − 1) (2 ≤ r < n). For real 2 × n Parseval frames (n ≥ 3), a local maximizer with positive least minor, and likewise a balanced frame with positive least minor, has least minor (4/n²) sin²(π/n) and exactly n ties; every real 2 × n Parseval frame (n ≥ 2) has least minor at most (4/n²) sin²(π/n) | propext, Classical.choice, Quot.sound |
| Balance is not sufficient at rank three | `BalanceRankThree/`, `BalanceRankThree/Statement.lean` | Two explicit real 3 × 6 frames with integer entries, compared by the least share (the least squared 3 × 3 minor divided by det(F F*)): the first has no vanishing minor, least share 1/72 and exactly the six cyclically consecutive column triples as ties, is balanced with weight 1/6 on each of them and has no other balancing weights; the second has the larger least share 149769/5639752. The least share, the ties and balance are invariant under F ↦ G F (G and F F* invertible) and agree with the least squared minor and balance on Parseval frames, and every F with F F* invertible has a Parseval normalization. Hence there is a balanced real Parseval 3 × 6 frame, with positive weight on every tie and unique weights, with least minor 1/72, and another real Parseval 3 × 6 frame with least minor 149769/5639752: balance does not imply a global maximizer at rank three. The strict local maximality of the first frame is not formalized. Eleven theorems are released and tied; the checks of which hypotheses are needed (`Hypotheses.lean`, `Controls.lean`) are proved and audited, but not released and not tied | propext, Classical.choice, Quot.sound |

The sha256 of every pinned statement file is in SHA256SUMS. In the last column, some supporting lemmas use a subset of
the three axioms; `ci/audit_check.py` lists the exact axioms of every audited name.

### Scope
- **Frames36.** "The 1/24 bound, the two-MUB attainment and M_C(3,6) = 1/24 are machine-checked in Lean 4 + Mathlib
  (axioms propext, Classical.choice, Quot.sound only)." The checked constants are `Frames36.Release.*`. The Lean proof
  follows the same route as the paper's proof (link lemma, rank lemma, five-point lemma, double count); it is not a
  line-by-line formalization (the five-point core uses a regrouped case split).
- **FramesTau.** "machine-checked: max τ = 1/2 − 1/√6 over complex 3 × 6 Parseval frames, attained by two MUBs (Lean 4
  + Mathlib; propext, Classical.choice, Quot.sound)". The checked constants are `FramesTau.Release.tau_bound` (the
  bound), `FramesTau.Release2.F0_tau` (the attainment) and `Frames36.Release.F0_parseval` (the two-MUB frame is
  Parseval).
- **Frames37.** Machine-checked: the frame F (rows 1, 2, 4 of the 7-point Fourier matrix, scaled by 1/√7) is Parseval,
  attains least squared minor 1/49, and so M_C(3,7) ≥ 1/49. The checked constants are `Frames37.Release.attainment`,
  `F_parseval`, `F_ge`, `F_sum`, `MC37_nonempty`, `MC37_bddAbove` and `MC37_lower`. Only the lower bound is
  established in Lean. The upper bound M_C(3,7) ≤ 1/49 is proved with computer assistance in
  "Erasure-robust Parseval frames with seven vectors — The sharp determinant bound in complex dimension three" by Ethan Hendren (all versions: DOI 10.5281/zenodo.25125524);
  it is not formalized here, and this library does not claim M_C(3,7) = 1/49. The minor classes
  (`Frames37.multiplicities`, `Frames37.value_classes`) and the two seven-line Fano systems formed by the 14 larger
  minors (`Frames37.fano_incidence`) are checked as well.
- **RectangularCB.** Machine-checked: `RectangularCB.det_mul` (rectangular Cauchy–Binet over a commutative ring, for
  every k and every finite linearly ordered column index type), `RectangularCB.sum_normSq` and
  `RectangularCB.sum_normSq_parseval` (the complex squared-minor identity and its Parseval form), and
  `RectangularCB.cauchyBinet36`, whose type is definitionally that of the pinned `Frames36.cauchyBinet`: the 3 × 6
  identity of Frames36 follows from the rectangular formula. `Frames36/` itself is unchanged.
- **FramesCeiling, BaseFive, DualFive.** Machine-checked: `FramesCeiling.Release.complex_ceiling`,
  `FramesCeiling.Release.complex_floor_ceiling` and `FramesCeiling.Release.complex_sup_ceiling` over ℂ, and
  `FramesCeiling.Release.real_ceiling`, `FramesCeiling.Release.real_floor_ceiling` and
  `FramesCeiling.Release.real_sup_ceiling` over ℝ (the real case is reduced to the complex one in
  `FramesCeiling/Real/`). The proof reduces every cell to the base cells (2,5) and (3,5) by the link and deletion steps
  and duality, as in the paper; `BaseFive.Release.exact_value` (M_C(2,5) = 1/12) and `DualFive.exact_value`
  (M_C(3,5) = 1/12) are the base cases, with their pointwise, floor and attainment forms.
- **Uniqueness.** Machine-checked: `Uniqueness.orbit_attains` (every frame U F0 with permuted and rephased columns,
  `Uniqueness.TwoMUB`, is Parseval, has m = 1/24, and has τ = 1/2 − 1/√6 in the form `Uniqueness.TauFloor`),
  `Uniqueness.equal_energy_of_minor` (m = 1/24 forces six equal column norms), `Uniqueness.optimizer_links` (in each
  link of a frame with m = 1/24, no two positive excesses share a vertex) and
  `Uniqueness.minor_optimal_of_tau_and_equal_energy` (equal norms and τ = 1/2 − 1/√6 give m = 1/24). The converse,
  that every optimizer is of the form `Uniqueness.TwoMUB` (Theorem 3.2, and the equality case of Theorem 5.5), is not
  formalized; it is proved in the paper only.
- **Local37.** Machine-checked: `Local37.local_theorem`, conditional on `Local37.ChartCertificate`. The hypothesis
  states that for every nonzero horizontal chart direction C ∈ ℂ^(3×4) with ‖C‖ ≤ 9/40 some triple has
  49 · N(F + C B) < det(I + C C*), where F is the (7,3) ETF and B the complementary rows of the 7-point Fourier
  matrix. The hypothesis is an explicit argument of the theorem; it is not proved in this library, and the theorem
  says nothing without it. Also checked: `Local37.packed_simplex`, which turns integer interval checks of a Gram
  matrix into strict positivity on a simplex.
- **ETF6.** Machine-checked: `ETF6.comparison`, for every frame satisfying `ETF6.ETF` (Parseval, diagonal 1/2, every
  off-diagonal Gram entry of squared modulus 1/20). The Lean proof finds a triangle of the conference matrix with
  product −1 directly; it does not use the classification of the complex (6,3) ETFs that the paper's proof uses.
- **Unbiased, Five.** Machine-checked: `Unbiased.paired_spectrum` (the minors of [I | H]/√2 and the subminors of H),
  `Unbiased.exact_two`, `Unbiased.exact_three`, `Unbiased.exact_four` and `Unbiased.exact_five` (the minima for every
  unitary H with all |H_ij|² = 1/d), and `Five.classification`. Because the classification of 5 × 5 complex Hadamard
  matrices is itself checked here, `Unbiased.exact_five` does not depend on it as an outside result.
- **PrimeFourier.** Machine-checked: `PrimeFourier.prime_fourier_minor` (Chebotarev's theorem on the minors of the
  Fourier matrix of prime order), `PrimeFourier.exact_family` (the minimum p^(−(k+1)) over the residue rows and its
  attainment by every arithmetic progression), `PrimeFourier.paley_family` (half that minimum for the bordered frame
  `PrimeFourier.border`), `PrimeFourier.paley_relative_density` and `PrimeFourier.relative_density_limit` (the same ρ
  for both frames, and ρ → 0). Lean states the Paley value for the explicit bordered quadratic-residue frame; that this
  frame is the Paley ETF of the paper is not formalized.
- **Paley.** Machine-checked: `Paley.distribution` (the census for every 4 × 8 frame F with F* F equal to the Paley
  Gram matrix `Paley.gram`) and `Paley.paley_distribution` (such a frame exists).
- **TwoRow.** Machine-checked: `TwoRow.Release.M_two`, `M_three`, `M_four`, `M_six` and `M_twelve` (the exact
  values), `six_pointwise`, `twelve_pointwise`, `six_attained` and `twelve_attained` (the bound for every frame and an
  attaining frame with equal column norms), `eight_lower`, `eight_upper`, `eleven_lower` and `eleven_upper` (bounds
  only), and `six_counts` and `twelve_counts`. The last two hold for every frame that reaches the optimum. They give
  the squared norm of each column and the number of columns at each squared determinant from it. No sharp value at
  n = 8 or n = 11 is formalized here. The sharp value at n = 8 is proved with computer assistance outside Lean (see `TwoRow/README.md`). A
  classification of the optimal frames up to symmetry is not formalized.
- **Eight.** Eight/ proves (4 − √2)/112 ≤ M_C(2,8) < 753/31250 (improving the v1.3.0 upper bound 137/5684), and that
  (4 − √2)/112 is the largest least squared minor among two-row Parseval frames whose minimizing pairs contain the
  square of an eight-cycle (`contact_maximum`). It also proves that M_C(2,8) = (4 − √2)/112 holds if and only if some
  optimal frame has this contact pattern (`global_iff`). The equality M_C(2,8) = (4 − √2)/112 itself is proved with
  computer assistance outside Lean (10.5281/zenodo.25130775) and is not formalized here. The checked constants are
  `Eight.Release.*`; `Eight.Release.M_attained` (every M_C(d,n) is attained) is proved in `Strict37/`.
- **Symmetry2n.** Symmetry2n/ formalizes Theorem A of 'Symmetry orbits of optimal complex two-row Parseval frames'
  (10.5281/zenodo.25218340): for n ≥ 3 the full orthogonal symmetry group of the Bloch directions of any maximizer has
  at most 120 elements, contains no rotation of order twelve or more, and has at least ⌈n/120⌉ (and at most n) site
  orbits. The statement that the icosahedron attains the bound 120 is not formalized. The checked constants are
  `Symmetry2n.Release.*`.
- **SharpMoment38.** SharpMoment38/ proves that every complex Parseval frame with 3 rows and 8 columns has
  Σ_{|T|=3} |det Φ_T|⁴ ≥ 1/48, that the minimum 1/48 is attained, and that, among such frames, equality holds
  exactly for whitened deletions of a SIC in ℂ³ (up to a unitary and the order of the columns). It also proves that
  the minimum over 3 × 9 Parseval frames is 1/72. The computer-assisted Theorem 2 of the source paper is not
  formalized. The source paper is "A sharp moment bound for eight complex columns" by Ethan Hendren (version 1.0, DOI 10.5281/zenodo.25239235; all versions: 10.5281/zenodo.25239234). The checked constants are `SharpMoment38.Release.*`.
- **SharpMoment39.** SharpMoment39/ proves that a complex Parseval frame with 3 rows and 9 columns has
  Σ_{|T|=3} |det Φ_T|⁴ = 1/72, the minimum proved in SharpMoment38/, exactly when its columns are 1/√3 times a SIC in
  ℂ³, up to one unitary common to all columns, and that such frames exist. It also proves that for every n ≥ 10, every
  complex Parseval frame with 3 rows and n columns has C(n,3) · Σ_{|T|=3} |det Φ_T|⁴ > 7/6; the value 7/6 is attained
  at n = 8 and n = 9. The minimum for n ≥ 10 is not determined here. The checked constants are
  `SharpMoment39.Release.*`.
- **DeletionMono.** DeletionMono/ proves, for every d ≥ 1 and n ≥ d + 2, that deleting one column of a complex
  d × n Parseval frame and whitening the remaining columns does not lower the normalized floor: if some complex d × n
  Parseval frame has every squared d × d minor at least t, then some complex d × (n − 1) Parseval frame has every
  squared minor at least t · n/(n − d) (`deletion_floor`). The proof deletes a column of largest norm. Hence
  C(n,d) · M_C(d,n) ≤ C(n − 1,d) · M_C(d,n − 1), that is, ρ_C(d,n) ≤ ρ_C(d,n − 1) (`deletion_monotone`). M is
  `FramesCeiling.M` of the pinned FramesCeiling statement. The checked constants are `DeletionMono.Release.*`.
- **TwoRowLower.** TwoRowLower/ proves two lower bounds for complex two-row Parseval frames, each by an explicit
  frame: M_C(2,7) ≥ 1/(25 + 2√5) (`seven_lower`); and, with R the unique real number R > 1 such that
  (R − 1)⁴ = 2R² (`nine_root`; R = (2 + √2 + √(2 + 4√2))/2 ≈ 3.0907), M_C(2,9) ≥ 1/(4(1 + R) + 16(2 + √2/2)) =
  1/(40 + 10√2 + 2√(2 + 4√2)) ≈ 1/59.676 (`nine_lower`). Only the lower bounds are formalized here. They are those of
  "Optimal two-row complex Parseval frames and a weighted Tammes problem" (10.5281/zenodo.25075730): that paper proves
  M_C(2,7) = 1/(25 + 2√5), whose upper bound is not formalized here, and gives 1/(4(1 + R) + 16(2 + √2/2)) as the lower
  bound L9; the value of M_C(2,9) is open.
  The checked constants are `TwoRowLower.Release.*`.
- **Antiprism8.** Antiprism8/ proves that the square-antiprism frame is Parseval and that every one of its 28 squared
  2 × 2 minors is at least (4 − √2)/112 (`antiprism_frame`), so M_C(2,8) ≥ (4 − √2)/112 (`eight_lower`). The frame:
  with s = 1/(1 + 2√2), z_k = (−1)^k √s and φ_k = kπ/4 (k = 0, …, 7), column k is
  (1/2)(√((1 + z_k)/2), e^{iφ_k} √((1 − z_k)/2)); every squared minor lies in ℚ(√2). The equality
  M_C(2,8) = (4 − √2)/112 is proved with computer assistance outside Lean (10.5281/zenodo.25130775) and is not
  formalized here. The checked constants are `Antiprism8.Release.*`.
- **Transfer38.** Transfer38/ formalizes the transfer step of "A shared row and a sharper determinant bound"
  (10.5281/zenodo.25221427), Section "Higher dimensions": complementation gives M_C(d,n) = M_C(n − d,n) (`M_compl`)
  and M_C(5,8) = M_C(3,8), ρ_C(5,8) = ρ_C(3,8) (`five_eight`); complementation carries the second-moment theorem
  of SharpMoment38/ to five rows (`moment58_lower`, `moment58_min`, `moment58_equality`); deletion, whitening and
  complementation give ρ_C(d,n) ≤ ρ_C(3,8) for n ≥ 9 and 3 ≤ d ≤ n − 3, and for (d,n) = (5,8) (`rho_transfer`,
  with the pointwise form `pointwise_transfer`). `TheoremB_of_A`: if ρ_C(3,8) < 20/29 then ρ_C(d,n) < 20/29 in
  the same range. The bound ρ_C(3,8) < 20/29 (Theorem A of that paper) is proved with computer assistance outside
  Lean and is only a hypothesis here. The checked constants are `Transfer38.Release.*`.

### Proved in Lean and proved on paper only
Of the paper's results, these are proved in the paper only (not formalized here):
- Theorem 3.2 (the optimizers of Theorem 3.1 are exactly the frames equivalent to two unbiased bases) and the equality
  case of Theorem 5.5; this library checks the "if" direction and steps of the proof (Uniqueness).
- In Theorem 4.1, M_C(3,7) < 1/42 (its proof uses Theorem 3.2); Corollary 4.2 is not restated in Lean.
- In Proposition 6.1, the comparison 1/8 < M_C(2,4) in (i), and the final sentence: two unbiased bases reach the
  ceiling 5/6 only at d = 3 (the bound ρ ≤ r(d) for every d).
- In Proposition 6.2, the identification of the bordered frame with the Paley ETF.
- In Proposition 6.3, the consequences 1/98 ≤ M_C(4,8) < 1/84 and the conditional statement.
- Proposition 7.2 as stated (a first-order certificate); `Local37.local_theorem` is a different, conditional statement.
- Every other numbered result of the paper not named in the Results table.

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
| `FramesCeiling.Release.complex_ceiling`, `FramesCeiling.Release.complex_floor_ceiling`, `FramesCeiling.Release.complex_sup_ceiling` | the ceiling 5/6 over ℂ | Theorem 4.1 |
| `FramesCeiling.Release.real_ceiling`, `FramesCeiling.Release.real_floor_ceiling`, `FramesCeiling.Release.real_sup_ceiling` | the ceiling 5/6 over ℝ | Theorem 4.1 |
| `CeilingProof.dual`, `CeilingProof.link`, `CeilingProof.deletion` | duality, link step, deletion step | Lemmas 2.1 and 2.3 |
| `BaseFive.Release.exact_value` | M_C(2,5) = 1/12 | (cited in the proof of Theorem 4.1) |
| `DualFive.exact_value` | M_C(3,5) = 1/12 | Theorem 4.1 |
| `Uniqueness.orbit_attains` | two unbiased bases attain m = 1/24 and the bound on τ | Theorems 3.2 and 5.5 ("if" direction) |
| `Uniqueness.equal_energy_of_minor`, `Uniqueness.optimizer_links` | equal norms and the link matching at an optimizer | Theorem 3.2 (steps of the proof) |
| `Uniqueness.minor_optimal_of_tau_and_equal_energy` | equal norms at the τ bound give m ≥ 1/24 | Appendix B (a step) |
| `Local37.local_theorem` | a quantitative local statement at the (7,3) ETF, conditional on `Local37.ChartCertificate` | compare Proposition 7.2 |
| `ETF6.comparison` | the complex (6,3) ETFs | Proposition 5.2 |
| `Unbiased.paired_spectrum`, `Unbiased.exact_two`, `Unbiased.exact_three`, `Unbiased.exact_four`, `Unbiased.exact_five` | two unbiased bases: the minor formula and the values in (i) to (iv) | Proposition 6.1 |
| `Five.classification` | complex Hadamard matrices of order 5 | used in Proposition 6.1(iv) |
| `PrimeFourier.prime_fourier_minor` | Chebotarev's theorem | used in Proposition 6.2 |
| `PrimeFourier.exact_family`, `PrimeFourier.paley_family`, `PrimeFourier.paley_relative_density`, `PrimeFourier.relative_density_limit` | the quadratic-residue ETFs and the Paley value | Proposition 6.2 |
| `Paley.distribution`, `Paley.paley_distribution` | the census of the Paley (8,4) ETF | Proposition 6.3 |

The results Frames37, RectangularCB, TwoRow, Eight, Symmetry2n, SharpMoment38 and SharpMoment39 are not results
of that paper; their Lean names are listed in `Frames37/README.md`, `RectangularCB/README.md`,
`TwoRow/README.md`, `Eight/README.md`, `Symmetry2n/README.md`, `SharpMoment38/README.md` and
`SharpMoment39/README.md`.

## What "pinned" means
A pinned statement file is fixed by its sha256 in SHA256SUMS. The proofs live in other files.
- **Frames36 and FramesTau.** Their statements were fixed before any proof was written (later edits changed
comments and theorem names only; the statements' content is unchanged). Each released
theorem is restated in the folder's `Release` file (`Release.lean`, and `Release2.lean` for the attainment of τ) and
tied to the pinned statement by `rfl` on its type. So the released theorem is, definitionally, the pinned statement.
The pinned files keep their own `sorry` placeholders; this is expected. `#print axioms` shows `sorryAx` for the pinned
names, and only the three standard axioms for the released ones. `FramesTau/Statement.lean` reuses the definitions of
`Frames36/Statement.lean` unchanged.
- **Frames37 and RectangularCB.** Their statement files state each released theorem as a proposition (a `def … : Prop`)
  and contain no `sorry`; they were written together with the proofs. Each released theorem is tied to its proposition
  by `rfl` on its type: in `Frames37/Release.lean`, and for RectangularCB in `RectangularCB/Check36.lean`.
- **FramesCeiling, BaseFive, DualFive.** The same convention as Frames37: the statement files define the propositions
  and contain no `sorry`. The released theorems of `FramesCeiling/Release.lean` have the pinned propositions as their
  types; those of `BaseFive/Release.lean` and `DualFive/Release.lean` are tied to them by `rfl` on their types.
- **TwoRow.** The same convention as BaseFive: `TwoRow/Statement.lean` defines the propositions and contains no
  `sorry`, and the released theorems of `TwoRow/Release.lean` are tied to them by `rfl` on their types.
- **Eight, Symmetry2n, SharpMoment38, SharpMoment39.** The same convention as TwoRow: `Eight/Statement.lean`,
  `Symmetry2n/Statement.lean`, `SharpMoment38/Statement.lean` and `SharpMoment39/Statement.lean` define the
  propositions and contain no `sorry`,
  and the released theorems of each `Release.lean` are tied to them by `rfl` on their types. `Strict37/` has no
  statement file; its theorem `Strict37.M_attained` is released as `Eight.Release.M_attained`.
- **DeletionMono, TwoRowLower.** The same convention as TwoRow: `DeletionMono/Statement.lean` and
  `TwoRowLower/Statement.lean` define the propositions and contain no `sorry`, and the released theorems of each
  `Release.lean` are tied to them by `rfl` on their types.
- **Local37.** `Local37/Statement.lean` pins the definitions used by `Local37.local_theorem`: the orbit of the (7,3) ETF
  (`Local37.Orbit`), the orbit distance (`Local37.orbitDistSq`) and the hypothesis `Local37.ChartCertificate`. It
  contains no `sorry`.
- **BalanceLaw, TieCount.** As for Frames36: `BalanceLaw/Statement.lean`, `TieCount/Statement.lean` and
  `TieCount/RankTwoStatement.lean` state the released theorems with a `sorry` placeholder, and each released theorem
  of `BalanceLaw/Release.lean` and `TieCount/Release.lean` is tied to its pinned statement by `rfl` on its type.
  `TieCount/Statement.lean` and `TieCount/RankTwoStatement.lean` use the definitions of `BalanceLaw/Statement.lean`
  unchanged. `#print axioms` shows `sorryAx` for the pinned names and only the three standard axioms for the released
  ones (`AxiomAudit.lean` and `AxiomAuditPins.lean` of each folder).
- **BalanceRankThree.** As for Frames36: `BalanceRankThree/Statement.lean` states the eleven released theorems with a
  `sorry` placeholder, and each released theorem of `BalanceRankThree/Release.lean` is tied to it by `rfl` on its type.
  Its definitions of minors, ties and balance are copies of those of `BalanceLaw/Statement.lean`. The hypothesis
  checks in `Hypotheses.lean` and `Controls.lean` are proved and printed by `AxiomAudit.lean`, but not released and not
  tied. `#print axioms` shows only the three standard axioms for every name it prints.
- **Uniqueness, ETF6, Five, Unbiased, PrimeFourier, Paley.** These folders have no separate statement file; their
  theorems are stated in their own modules, with the definitions of the pinned files where they use them.

## Known build warnings
The build prints 33 "declaration uses `sorry`" warnings: six from `Frames36/Statement.lean`, two from
`FramesTau/Statement.lean`, 6 from `BalanceLaw/Statement.lean`, 2 from `TieCount/RankTwoStatement.lean`, 6 from
`TieCount/Statement.lean`, 11 from `BalanceRankThree/Statement.lean`. They come only from these pinned statement files, whose statement declarations keep a
`sorry` placeholder by design (see "What pinned means" above); no other file prints one. No released theorem depends on
them: the axiom audit prints the axioms of every released theorem and of the lemmas behind it, and `ci/audit_check.py`
requires exactly the listed axioms for each name (only propext, Classical.choice and Quot.sound, or a subset), and
`sorryAx` only for the pinned statement names (`Frames36.minor_bound`, `Frames36.MC36`, `FramesTau.tau_bound`,
`FramesTau.F0_tau`, and the pinned names of BalanceLaw and TieCount). The pinned names of BalanceRankThree are not
printed.

The build also prints linter warnings: unused tactics and "this tactic is never executed" in `Frames36/Attain.lean`
(generated proofs), unused simp arguments, unused variable names in `FramesTau/WeightedFivePointCore.lean`, and one
`push_neg` deprecation. They do not affect the proofs (the kernel checks every proof; the axiom audit is the check of
record). The build check does not ignore them: `ci/warning_baseline.tsv` pins their exact count per file and message,
and any new or extra warning fails the check. Of the folders added after version 1.0, Symmetry2n, SharpMoment38,
SharpMoment39 and Antiprism8 also print linter warnings of these kinds (unused simp arguments, unused variable
names, unused tactics); they are pinned in the same baseline. BalanceRankThree prints one, for the hypothesis `hF` of
`gl_invariant`, which its proof does not use.

## Layout
```
lean-toolchain, lakefile.toml   one shared pin: Lean v4.33.0, Mathlib db584cd6d46c92f209a44c0f1c829460d327499d
Frames36/                       M_C(3,6) = 1/24 (README.md: modules and notes)
FramesTau/                      max τ = 1/2 − 1/√6 (README.md: modules and notes)
Frames37/                       M_C(3,7) ≥ 1/49; upper bound proved outside Lean (README.md)
RectangularCB/                  rectangular Cauchy–Binet (README.md: modules and notes)
FramesCeiling/                  the five-sixths ceiling over ℂ; Real/: over ℝ
BaseFive/                       M_C(2,5) = 1/12
DualFive/                       M_C(3,5) = 1/12
Uniqueness/                     two unbiased bases attain both optima; steps toward uniqueness
Local37/                        a local statement at the (7,3) ETF, conditional on Local37.ChartCertificate
ETF6/                           the complex (6,3) ETFs
Five/                           complex Hadamard matrices of order 5
Unbiased/                       two unbiased bases in dimensions 2 to 5
PrimeFourier/                   the quadratic-residue frames
Paley/                          the Paley (8,4) ETF
TwoRow/                         complex 2 × n frames: M_C(2,n) for n = 2, 3, 4, 6, 12 (README.md: modules and notes)
Strict37/                       every M_C(d,n) is attained (compactness; used by Eight)
Eight/                          complex 2 × 8 frames: bounds and the contact pattern (README.md)
Symmetry2n/                     the symmetry group of an optimal complex 2 × n frame (README.md)
SharpMoment38/                  the second moment of 3 × 3 minors, 3 × 8 and 3 × 9 (README.md)
SharpMoment39/                  the equality case at 3 × 9 and the bound for n ≥ 10 (README.md)
DeletionMono/                   deleting a column: ρ_C(d,n) ≤ ρ_C(d,n − 1)
TwoRowLower/                    lower bounds for M_C(2,7) and M_C(2,9)
Antiprism8/                     M_C(2,8) ≥ (4 − √2)/112 by the square antiprism
Transfer38/                     complementation and the (d, n) transfer of the 3 × 8 results
BalanceLaw/                     the balance law at a local maximizer (necessity), and the oblique projections
TieCount/                       lower bounds for the number of ties; real frames with two rows
BalanceRankThree/               balance is not sufficient at real rank three (two 3 × 6 frames)
ci/                             the build check (with the warning baseline) and the axiom audit
CHANGELOG.md                    what each version added
SHA256SUMS                      the sha256 of every other file of the library, except the build workflow (.github/)
LICENSE, NOTICE                 Apache-2.0
```
Each folder has an `AxiomAudit.lean` (FramesTau also `AxiomAudit2.lean`, FramesCeiling also `Real/AxiomAudit.lean`,
Symmetry2n also `Audit.lean`, BalanceLaw and TieCount also `AxiomAuditPins.lean`).

## Build and check
```
sha256sum -c SHA256SUMS
lake exe cache get
LIBS="Frames36 FramesTau Frames37 RectangularCB FramesCeiling BaseFive DualFive Uniqueness Local37 ETF6 Five Unbiased PrimeFourier Paley TwoRow Strict37 Eight Symmetry2n SharpMoment38 SharpMoment39 DeletionMono TwoRowLower Antiprism8 Transfer38 BalanceLaw TieCount BalanceRankThree"
lake build $LIBS 2>&1 | tee build.log
find $LIBS -name '*.lean' | LC_ALL=C sort | sed 's#\.lean$##; s#/#.#g' > modules.txt
bash ci/check_build.sh build.log modules.txt
for f in $(find $LIBS -name 'AxiomAudit*.lean' | LC_ALL=C sort) Symmetry2n/Audit.lean; do lake env lean "$f"; done 2>&1 | tee audit.log
python3 -I ci/audit_check.py audit.log
```
- `sha256sum -c SHA256SUMS` checks every file except the build workflow (`.github/`), the twenty-two pinned statement
  files included, before anything is built.
- `ci/check_build.sh` requires that every module is built, that there are no errors, that `sorry` appears only in
  the pinned statements of Frames36, FramesTau, BalanceLaw, TieCount and BalanceRankThree (with fixed counts), and that the warnings equal
  `ci/warning_baseline.tsv`.
- `ci/audit_check.py` compares every `#print axioms` line with one expected table.

## License
Apache-2.0 (LICENSE, NOTICE).
