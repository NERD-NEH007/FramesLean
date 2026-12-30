# FramesLean

Machine-checked results on frames, in Lean 4 with Mathlib. The library grows by one folder per result. A result enters
the library only after an independent source read and a clean rebuild from scratch.

Library DOI (all versions): 10.5281/zenodo.24987008. Latest version 1.10.0: 10.5281/zenodo.25773540. Earlier
versions: 1.9.0, 10.5281/zenodo.25668300; 1.8.0, 10.5281/zenodo.25619100; 1.7.0, 10.5281/zenodo.25551615; 1.6.0, 10.5281/zenodo.25314307; 1.5.0, 10.5281/zenodo.25253090; 1.4.0, 10.5281/zenodo.25242923; 1.3.0, 10.5281/zenodo.25222931; 1.2.0, 10.5281/zenodo.25075503; 1.0.0, 10.5281/zenodo.24987009. CHANGELOG.md lists what each version
added.

Most results are from the paper "Erasure-robust Parseval frames: exact max–min minors and the optimality of unbiased
bases", DOI 10.5281/zenodo.24987005; theorem numbers below are those of that version of the paper. The two-row
results (`TwoRow/`) are from the paper "Optimal two-row complex Parseval frames and a weighted Tammes problem"
(10.5281/zenodo.25075730) and, for what equality forces at n = 6 and n = 12, Section 6 of "Symmetry orbits of
optimal complex two-row Parseval frames" (10.5281/zenodo.25132010). The balance law, the tie bounds and the
rank-three example (`BalanceLaw/`, `TieCount/`, `BalanceRankThree/`) are from the paper "A balance law for max–min
minors of Parseval frames" (10.5281/zenodo.25551669). The nine folders added in version 1.8.0 are described in
"Version 1.8.0" below. Their sources: SpinorValue, RealFlagThree and FlagThree, 10.5281/zenodo.25578286; StripErasure,
10.5281/zenodo.25545200; FriedmanSaddle, 10.5281/zenodo.25544533; TwoRowOrder and SimplexRecursion, 10.5281/zenodo.25546537.
The folder added in version 1.9.0 is described in "Version 1.9.0" below. The three-row rule of FrameDeletion
(`inv_share_ge_three`) is the deletion rule of the paper "Signed logarithmic certificates and optimal worst-minor designs for nine through twelve real Parseval measurements" (10.5281/zenodo.25139023).
The two folders added in version 1.10.0, DeficitIdentity and RelationAMGM, are described in "Version 1.10.0" below.
Their source is the paper "Certificates for max–min problems on products: weighted AM–GM, relative entropy and an exact deficit" (10.5281/zenodo.25773475).
The main results of CenteredCodimTwo and CenteredTwoRow are not in a paper yet. A frame here is a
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
| The flat pure spinor | `SpinorValue/`, `SpinorValue/Statement.lean` | Spinor coordinates indexed by the subsets of `Fin n`, with the creation and annihilation operators: the canonical anticommutation relations (`car`, `adjoint`, `act_anticomm`); a nonzero spinor has at most n linearly independent annihilators in the span of the generators (`annihilator_card_le`); the flat vector (1 on every even subset, 0 on every odd one) is even and pure (`flat_isEven`, `flat_annih`, `flat_pure`); there are 2^(n − 1) even subsets (`card_evens`), the shares of a nonzero even spinor sum to 1 (`share_sum`), some share is at most 1/2^(n − 1) (`exists_share_le`), and every share of the flat vector equals 1/2^(n − 1) (`flat_share`); hence the largest least share over the even pure spinors is 1/2^(n − 1), over ℝ and over ℂ (`value`, for any `RCLike` field) | propext, Classical.choice, Quot.sound |
| Centered real frames with n = r + 2: the value 12/(n²(n² − 1)) | `CenteredCodimTwo/`, `CenteredCodimTwo/Statement.lean` | For a centered real r × (r + 2) Parseval frame (columns summing to zero), a unit vector t with entry sum zero describes the row space (`exists_spacing`, `exists_frame_of_spacing`), and the squared minor on the columns other than i and j is (t j − t i)²/n (`minor_eq`); the largest least squared minor is 12/(n²(n² − 1)), n = r + 2 (`least_le_value`, `isGreatest_value`), reached exactly when t is equally spaced (`least_eq_value_iff`), with the optimal frame unique up to an orthogonal r × r matrix on the left and the order of the columns (`optimum_unique`); with least gap h and one gap R h the least squared minor is at most `gapBound r k R`, with equality exactly when all other gaps equal h, attained for every position and every R ≥ 1 when r ≥ 1 (`least_le_gapBound`, `gapBound_eq_iff`, `gapBound_attained`); two frames with exact entries (`threeFrame_spec`, `fourFrame_spec`) | propext, Classical.choice, Quot.sound |
| Worst-case erasures and thin slabs | `StripErasure/`, `StripErasure/Statement.lean` | For real k × n Parseval frames, `leastSq F T` is, for k ≥ 1, the least eigenvalue of the Gram sum of the columns in T (`leastSq_isLeast_eigenvalue`), Parseval frames exist for k ≤ n (`parseval_nonempty`) and `Sig k n s` is attained (`sig_attained`); for d ≥ 1 slab widths are attained, and for n ≥ d + 1 a repeated point gives width zero (`slabWidth_attained`, `pointWidth_eq_zero_of_repeat`); w 1 n = 1/(n − 1) for n ≥ 2 (`w_one`); with d ≥ 1, k = d + 1 and m = ⌈n/(2k)⌉, 2 (w d n)²/(k (k + 3) n) ≤ Sig k n k for n ≥ k and Sig k n k ≤ 2 k² (w d m)²/n for n ≥ 2k² (`sigma_le_width`, `exists_frame_ge_width`, `strip_theorem`); every real k × n Parseval frame has s columns with least squared singular value at most 32 k³ s³/n³ when 2 ≤ k ≤ s and 2ks ≤ n (`ceiling_pointwise`, `sig_le_ceiling`); 1/(5n(n − 1)²) ≤ Sig 2 n 2 ≤ 2048/n³ for n ≥ 8 (`two_rows_order`); three equally spaced columns in the plane (`triFrame_spec`) | propext, Classical.choice, Quot.sound |
| Real full flags of ℝ³: the value 1/16 | `RealFlagThree/`, `RealFlagThree/Statement.lean` | For orthogonal 3 × 3 matrices U and the extremal coordinates `coord U σ` of the flag of U: the complementary-minor identity (`minor_identity`); some coordinate is at most 1/16 (`exists_le`); the matrix `witness` is orthogonal, has every coordinate at least 1/16 and exactly the ties `tieA`, `tieB` (`witness_mem`, `witness_ties`); the largest least coordinate over the orthogonal group is 1/16 (`value`); every maximizer has squared first and last columns equal to one same permutation of (1/4, 1/4, 1/2) (`eq_case`) and exactly two least coordinates (`max_two_ties`); the product of the two tied coordinates has largest value 1/16, attained at `gapPoint` (`gapPoint_mem`, `tie_product`) | propext, Classical.choice, Quot.sound |
| 2/n³ ≤ M_C(2,n) ≤ 16(n − 1)/n⁴ | `TwoRowOrder/`, `TwoRowOrder/Statement.lean` | For complex 2 × n Parseval frames, with M n the largest least squared 2 × 2 minor: Bloch vectors of the columns (`bloch_dot_self`, `bloch_surjective`, `mem_parseval_iff`, `minor_eq`, `sum_minors_through`); disjoint caps on the unit sphere (`cap_packing`); the average bound (`least_le_average`); least F ≤ 16(n − 1)/n⁴ (`least_le`); a frame with all columns of energy 2/n and least squared minor at least 2/n³ (`exists_frame_ge`); M n is attained (`M_attained`); 2/n³ ≤ M n ≤ 16(n − 1)/n⁴ for n ≥ 2 (`M_bounds`); M 2 = 1 (`M_two`); the tetrahedral 2 × 4 frame has every squared minor 1/6 (`tetraFrame_spec`). The value of M n for n ≥ 3 is not stated, except that `least_le_average` and `tetraFrame_spec` together give M 4 = 1/6 | propext, Classical.choice, Quot.sound |
| A saddle point of the likelihood function of the squared Grassmannian | `FriedmanSaddle/`, `FriedmanSaddle/Statement.lean` | At d = 3, n = 6, for the explicit matrix `A0` and data vector `uStar`: the twenty column sets (`tri_enum`); the twenty minors at `A0`, none zero (`minor_values`, `Qsum_A0`); `A0` is a critical point of `logL uStar` (`critical`); the second derivative along every line is the quadratic form of the explicit rational matrix `Hq` (`hessian`), positive along `W` and negative along `J` (`second_W`, `second_J`); `Hq` is negative definite on the first eight coordinates and nondegenerate (`hess_negDef8`, `hess_nondegenerate`); `A0` is a strict local minimum along `W` and a strict local maximum along `J` (`along_W`, `along_J`), neither a local maximum nor a local minimum of `logL uStar` (`not_extremum`), and not a local maximum of `Lfun uStar` (`not_localMax_L`) | propext, Classical.choice, Quot.sound |
| Complex full flags of ℂ³: the value 1/9 | `FlagThree/`, `FlagThree/Statement.lean` | For unitary 3 × 3 matrices U and the extremal coordinates `coord U σ` of the flag of U: the complementary-minor identity (`minor_identity`); phases on the rows and columns change no coordinate (`torus_invariant`); some coordinate is at most 1/9 (`exists_le`); the Fourier matrix and its complex conjugate are unitary with every coordinate 1/9 (`fourier_mem`, `fourier_coord`, `conj_fourier`); the largest least coordinate over the unitary group is 1/9 (`value`); at every maximizer the first and last columns are flat (`flat_of_max`) and the phase vector is a rotation of (1, ω, ω²) or of (1, ω², ω) (`phases_of_max`) | propext, Classical.choice, Quot.sound |
| Centered real 2 × n frames: the power-of-two law | `CenteredTwoRow/`, `CenteredTwoRow/Statement.lean` | Every real 2 × n Parseval frame has least squared minor at most ν n = (4/n²) sin²(π/n) (`least_le_nu`); for n ≥ 3 the equally spaced frame attains it (`least_regFrame`) and is the only frame that does, up to an orthogonal matrix on the left, a reordering of the columns and column signs (`eq_regular_of_least_eq_nu`); for n ≥ 3 a centered frame reaches ν n exactly when a signing of the equally spaced columns sums to zero (`signing_iff`), which happens when an odd prime divides n and not when n is a power of two (`signing_of_odd_prime_dvd`, `no_signing_of_two_pow`); for n ≥ 3 some centered frame reaches ν n if and only if n is not a power of two (`power_of_two_law`); for n = 2^a ≥ 4 every centered frame, and the attained maximum, lies strictly below ν n (`least_lt_nu_of_two_pow`, `exists_isMaxOn`, `sup_lt_nu_of_two_pow`); ν 6 = 1/36 and a centered 2 × 6 frame attains it at exactly six column pairs (`nu_six`, `sixFrame_spec`) | propext, Classical.choice, Quot.sound |
| The lower endpoints of the complex rank-r frame window, CONDITIONAL on five pen inputs | `SimplexRecursion/`, `SimplexRecursion/Statement.lean` | Pure arithmetic from hypotheses: for any b satisfying `Inputs b` (one point, packing, the complex Lefmann bound for an even number of points, the simplex recursion, on d ≤ 8 and 1 ≤ k ≤ d + 1), r + 2 b(r, r − 1) is at least 16/3, 13/2, 153/20, 26/3, 1371/140 and 109/10 for r = 4, …, 9, and at least 87/10 for r = 7 if also `Plane b` (b(3,2) ≥ 7/12) (`rank_four`, …, `rank_nine`, `rank_seven_plain`); each value is attained by some b meeting the same hypotheses (`rank_four_exact`, …, `rank_nine_exact`, `rank_seven_plain_exact`). Nothing here is a machine-checked bound for frames | propext, Classical.choice, Quot.sound; `Inputs` and `Plane` are explicit hypotheses, not axioms |
| Deleting a column: the least share of a real k × (n + 1) matrix | `FrameDeletion/`, `FrameDeletion/Statement.lean` | For a real k × (n + 1) matrix F, share(F) is its least squared k × k minor divided by the sum of all of them, and F_i is F with column i deleted. With k ≤ n and every k × k minor of F nonzero: share(F) > 0 (`share_pos`); (Σ_i 1/share(F_i))/(n + 1 − k) ≤ 1/share(F) (`inv_share_ge`), and the same with any bounds v_i ≥ share(F_i) in place of share(F_i) (`inv_share_ge_of_le`); with one bound v for every deletion, share(F) ≤ ((n + 1 − k)/(n + 1)) v (`share_le_of_le`); some deletion has share at least ((n + 1)/(n + 1 − k)) share(F) (`exists_delete_share_ge`); for three rows and n ≥ 3, the factor 1/(n − 2) (`inv_share_ge_three`). With k ≤ n alone, the least squared minor does not decrease under deletion (`least_le_least_delete`); for every F, the squared minors of the n + 1 deletions sum to (n + 1 − k) times those of F (`sum_total_delete`) | propext, Classical.choice, Quot.sound |
| The deficit identity | `DeficitIdentity/`, `DeficitIdentity/Statement.lean` | For positive vectors F and x on a finite index set that satisfy the same finitely many monomial relations (`Rel`), and real weights w and multipliers λ with **Σ w = 1** and the **balance 2 share(F) − 2 w = Σ_ρ λ_ρ a_ρ** (share(F)_S = F_S²/Σ_U F_U², a_ρ the vector `avec` of relation ρ at F): G_w(F) − G_w(x) = K(F, x) + Σ_ρ λ_ρ B_ρ(F, x), where G_w(x) = Σ_S w_S log share(x)_S (`deficit_identity`); K and every B_ρ are Kullback–Leibler divergences (`K_eq_kl`, `B_eq_kl`) and nonnegative (`K_nonneg`, `B_nonneg`); with every λ_ρ ≥ 0, G_w(x) ≤ G_w(F) (`G_le_of_lam_nonneg`), and if also w ≥ 0 and w is nonzero only on least shares of F, some share of x is at most the least share of F (`least_share_le`); the two steps `size_step` and `relation_step` | propext, Classical.choice, Quot.sound |
| The certificate inequality | `RelationAMGM/`, `RelationAMGM/Statement.lean` | Weighted AM–GM on a size line Σ_S c_S x_S^d ≤ H and on monomial relations Σ_j mono(e_ρj)(x) ≤ mono(e_ρ)(x), for positive x, with weights w ≥ 0 summing to 1 (c ≥ 0, with c_S > 0 where w_S > 0), multipliers λ_ρ ≥ 0 and splits θ_ρj > 0 with Σ_j θ_ρj = 1 whose exponents `alpha` are nonnegative and sum to d: C m^d ≤ H for every m > 0 with m ≤ x_S for all S, where log C = Σ_S w_S log(c_S/w_S) − Σ_ρ λ_ρ Σ_j θ_ρj log θ_ρj, a term with w_S = 0 counting as 0 (`certified_bound`; the steps `size_step`, `relation_step`, `log_bound`); for d = 2 and c = 1, m²/Σ_S x_S² ≤ 1/C (`share_bound`); `sharp_example` computes C = 3 for three variables, no relation and uniform weights. This is the inequality only: no certificate, certificate checker or bound for a particular family is checked here | propext, Classical.choice, Quot.sound |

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
  bound L9. Version 2.0 of that paper (10.5281/zenodo.25292603) proves, with computer assistance, that M_C(2,9) = L9;
  that equality is not formalized here, and this library proves only the lower bound.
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

### Version 1.8.0
Nine folders are added. For each, the pinned file `Statement.lean` states the released theorems with a `sorry`
placeholder; the theorems of `Release.lean` are the released ones.
- **Kernel check of the nine folders.** For SpinorValue, FlagThree, RealFlagThree, CenteredTwoRow, FriedmanSaddle,
  StripErasure, CenteredCodimTwo and TwoRowOrder: "FORMALLY VERIFIED (Lean 4.33.1 kernel). Our modules were rebuilt and replayed with leanchecker; Mathlib v4.33.1 was used as officially prebuilt and was not replayed." For
  SimplexRecursion: "Formally verified in Lean (4.33.1 kernel), CONDITIONAL on five pen inputs. Our modules were rebuilt and replayed with leanchecker; Mathlib v4.33.1 was used as officially prebuilt and was not replayed." The kernel is that of Lean 4.33.1, the version with the kernel soundness
  fixes lean4 #14806 and #14807. Mathlib is used as its official prebuilt files for commit 0df444a360 (Mathlib tag
  v4.33.1) and is not re-checked by this project; the replay with leanchecker covers this library's modules only.
- **Folders of earlier versions.** Every module of the folders of versions 1.0 to 1.7 was rebuilt from source with Lean 4.33.1 and replayed with leanchecker, against the same prebuilt Mathlib. In that run a separate audit also compared the released theorems of BalanceLaw, TieCount and BalanceRankThree with their pinned statements; it did not cover the other folders of earlier versions. Where a folder ties its released theorems to its statement file by `rfl` (see "What 'pinned' means"), that check is part of every build, and it passed in that run too.
- **SpinorValue.** SpinorValue/ models the spinor module of `Fin n` on the exterior algebra: a vector is a family of
  coordinates, one for each subset of `Fin n`. A spinor is pure (`IsPure`) when it is nonzero and annihilated by n
  linearly independent elements of the span of the generators. The share of an even subset is its squared coordinate
  divided by the sum over all even subsets. `SpinorValue.value`: the largest least share over the even pure spinors is
  exactly 1/2^(n − 1), attained by the flat vector, over ℝ and over ℂ (any `RCLike` field). Not formalized: the spin
  group or its action, the identification of `IsPure` with the orbit of the vacuum or with the isotropic Grassmannian,
  the Pfaffian formula, other normalizations, uniqueness of the maximizer, and any statement about Grassmannians or
  frames. `Release.lean` prints the axioms of the twelve released theorems.
- **CenteredCodimTwo.** CenteredCodimTwo/ treats real r × n Parseval frames with n = r + 2 whose columns sum to zero.
  `CenteredCodimTwo.isGreatest_value`: the largest least squared minor is 12/(n²(n² − 1)); `least_eq_value_iff` and
  `optimum_unique` give the optimal frames (equally spaced t; unique up to an orthogonal matrix on the left and the
  order of the columns); `least_le_gapBound`, `gapBound_eq_iff` and `gapBound_attained` give the bound with one
  enlarged gap. Its definitions `minor`, `least` and `parseval` are copies of those of `BalanceLaw/Statement.lean`. Not
  formalized: complex frames, frames with more than r + 2 columns, frames that are not centered, signings.
- **StripErasure.** StripErasure/ compares the best worst-case erasure `Sig k n s` of real k × n Parseval frames with
  `w d n`, the supremum over n points of the unit cube of ℝ^d of the least width of a slab containing d + 1 of them:
  `StripErasure.strip_theorem` gives, with d ≥ 1, k = d + 1 and m = ⌈n/(2k)⌉, 2 (w d n)²/(k (k + 3) n) ≤ Sig k n k (n ≥ k)
  and Sig k n k ≤ 2 k² (w d m)²/n (n ≥ 2k²); `ceiling_pointwise` and `sig_le_ceiling` give the ceiling 32 k³ s³/n³;
  `two_rows_order` gives 1/(5n(n − 1)²) ≤ Sig 2 n 2 ≤ 2048/n³ for n ≥ 8. Not formalized: complex frames, a lower bound
  of order s³/n³ for s > k, the exact value of Sig 2 n 2, any asymptotic statement or exponent, any bound for w d n
  with d ≥ 2.
- **RealFlagThree.** RealFlagThree/ treats the flags of the first columns of an orthogonal 3 × 3 matrix U and their
  extremal coordinates `coord U σ` (weight ρ). `RealFlagThree.value`: the largest least coordinate over the orthogonal
  group is 1/16 (the complex value is 1/9, see FlagThree); `eq_case` and `max_two_ties` describe the maximizers;
  `tie_product` gives the largest product 1/16 of the two tied coordinates. Not formalized: the flag variety as a
  quotient, balance weights or duality, weights other than ρ, the complex case, ℝ^n for n ≥ 4.
- **TwoRowOrder.** TwoRowOrder/ proves `TwoRowOrder.M_bounds`: for every n ≥ 2, 2/n³ ≤ M n ≤ 16(n − 1)/n⁴, where
  M n is the largest least squared minor of a complex 2 × n Parseval frame (`M_attained`: it is attained). The upper
  bound compares the areas of disjoint caps on the unit sphere (`cap_packing`); the lower bound is an explicit frame
  with all columns of energy 2/n. Its definitions `minor`, `least` and `parseval` are copies of those of
  `BalanceLaw/Statement.lean`. Not formalized: the value of M n for n ≥ 3, except that `least_le_average` and
  `tetraFrame_spec` together give M 4 = 1/6; the limit of n³ M n; optimal frames; real frames; more than two rows.
- **FriedmanSaddle.** FriedmanSaddle/ states, with every number exact, an explicit saddle point `A0` of the
  logarithm `logL uStar` of the likelihood function of the squared Grassmannian at d = 3, n = 6 for the data vector
  `uStar`: `critical`, `hessian`, `second_W`, `second_J`, `hess_negDef8`, `hess_nondegenerate`, `along_W`, `along_J`,
  `not_extremum` and `not_localMax_L` (not a local maximum of the likelihood function `Lfun uStar` itself). That `Hq`
  has one positive and eight negative eigenvalues follows by a count of dimensions that is not formalized. Not
  formalized: the conjecture itself, the counts of regions, sign vectors, local maxima or critical points, the
  persistence of the saddle for an open cone of data vectors, the second critical configuration and the two local
  maxima in one region, eigenvalues or the signature as such, any other case.
- **FlagThree.** FlagThree/ treats the flags of the first columns of a unitary 3 × 3 matrix U and their extremal
  coordinates `coord U σ` (weight ρ). `FlagThree.value`: the largest least coordinate over the unitary group is 1/9,
  attained by the Fourier matrix and its complex conjugate; `flat_of_max` and `phases_of_max` describe the maximizers.
  Not formalized: the flag variety as a quotient, or that there are exactly two maximizing flags modulo the torus;
  weights other than ρ; balance weights or a dual certificate; the real case; ℂ^n for n ≥ 4.
- **CenteredTwoRow.** CenteredTwoRow/ proves `CenteredTwoRow.power_of_two_law`: for n ≥ 3 some centered real 2 × n
  Parseval frame (columns summing to zero) has least squared minor ν n = (4/n²) sin²(π/n) if and only if n is not a
  power of two; `sup_lt_nu_of_two_pow`: for n = 2^a ≥ 4 the maximum over the centered frames is strictly below ν n.
  `least_le_nu` and `eq_regular_of_least_eq_nu` are the bound and its equality case without centering. Its definitions
  `minor`, `least`, `parseval`, `nu` and `regFrame` are copies of those used for the balance law at real rank two. Not
  formalized: the value of the maximum when n is a power of two, complex frames, more than two rows, point sets.
- **SimplexRecursion: conditional.** These theorems are arithmetic consequences of hypotheses that are not proved in Lean. `b k d` is any real function that satisfies
  the four inequalities of `Inputs` (one point, packing, Lefmann's bound over C for an even number of points, and the simplex recursion, for d <= 8 and k <= d + 1).
  At rank 7 the value 87/10 also needs the plane bound b(3,2) >= 7/12 (`Plane`); without it the value is 26/3. Under these hypotheses r + 2b(r, r-1) is at least
  16/3, 13/2, 153/20, 87/10, 1371/140 and 109/10 for r = 4, ..., 9, and some function b that meets the hypotheses attains each value, so these hypotheses give no more.
  The link to complex frames, and the hypotheses in the cases these bounds use, are proved by hand in "The least minor of optimal Parseval frames and the
  Heilbronn exponent", version 1.2 (10.5281/zenodo.25546537), and the plane bound in 10.5281/zenodo.25545046. Nothing here is a machine-checked bound for frames.
  The five pen inputs are the four hypotheses of `SimplexRecursion.Inputs` (one point, packing, the complex Lefmann
  bound for an even number of points, the simplex recursion) and `SimplexRecursion.Plane` (b(3,2) ≥ 7/12, used at
  rank 7 only). `Release.lean` restates the fourteen pinned theorems word for word; `Sharp.lean` shows, for each rank,
  for which numbers the lower-bound and the exact theorem stay true.

### Version 1.9.0
One folder is added, FrameDeletion. Its pinned file `Statement.lean` states the released theorems with a `sorry`
placeholder; the theorems of `Release.lean` are the released ones. The files of version 1.8.0 are unchanged except
README.md, CHANGELOG.md, `lakefile.toml`, `ci/audit_check.py`, `ci/check_build.sh`, `ci/warning_baseline.tsv`, the build
workflow and SHA256SUMS.
- **Kernel check of the folder.** For FrameDeletion: "FORMALLY VERIFIED (Lean 4.33.1 kernel). Our modules were rebuilt and replayed with leanchecker; Mathlib v4.33.1 was used as officially prebuilt and was not replayed." The toolchain is
  that of version 1.8.0 (Lean 4.33.1, Mathlib 0df444a360, tag v4.33.1).
- **Every folder.** For version 1.9.0 every module of every folder was rebuilt from source with Lean 4.33.1 and
  replayed with leanchecker, in one run, against the same prebuilt Mathlib. In that run a separate audit also compared
  the released theorems of BalanceLaw, TieCount, BalanceRankThree, the nine folders of version 1.8.0 and the
  folder of version 1.9.0 with their pinned statements; it did not cover the other folders of earlier versions. Where a
  folder ties its released theorems to its statement file by `rfl` (see "What 'pinned' means"), that check is part of
  every build, and it passed in that run too.
- **FrameDeletion.** FrameDeletion/ treats real k × (n + 1) matrices F (no Parseval condition: the share is scale
  free), their least share `share F` (the least squared k × k minor divided by the sum of all of them) and the matrices
  `delete F i` with one column deleted. `FrameDeletion.inv_share_ge`: if k ≤ n and every k × k minor of F is nonzero,
  then (Σ_i 1/share(F_i))/(n + 1 − k) ≤ 1/share(F); `inv_share_ge_of_le`, `share_le_of_le` and
  `exists_delete_share_ge` are its forms with bounds, with one equal bound, and as "some deletion raises the share by the
  factor (n + 1)/(n + 1 − k) at least"; `inv_share_ge_three` is the three-row form with the factor 1/(n − 2), the deletion rule of the real three-row
  paper cited above (10.5281/zenodo.25139023).
  `sum_total_delete` is the double count behind it: every k × k minor of F is a minor of exactly n + 1 − k of the
  deletions. This is the first part of the deletion theorem only; a merged certificate built from it is not formalized.
  `Hypotheses.lean` shows what fails without each hypothesis; for k > n some of its versions hold only through Lean's
  conventions (division by zero is zero, the infimum of an empty family is zero) and are not statements about frames.

### Version 1.10.0
Two folders are added, DeficitIdentity and RelationAMGM. For each, the pinned file `Statement.lean` states the
released theorems with a `sorry` placeholder; the theorems of `Release.lean` are the released ones. The files of
version 1.9.0 are unchanged except README.md, CHANGELOG.md, `lakefile.toml`, `ci/audit_check.py`,
`ci/check_build.sh`, `ci/warning_baseline.tsv`, the build workflow and SHA256SUMS.
- **Kernel check of the two folders.** For DeficitIdentity and RelationAMGM: "FORMALLY VERIFIED (Lean 4.33.1 kernel). Our modules were rebuilt and replayed with leanchecker; Mathlib v4.33.1 was used as officially prebuilt and was not replayed." The toolchain is
  that of version 1.8.0 (Lean 4.33.1, Mathlib 0df444a360, tag v4.33.1).
- **Every folder.** Every module of every folder of version 1.10.0 was rebuilt from source with Lean 4.33.1 and
  replayed with leanchecker, in one run, against the same prebuilt Mathlib. In that run a separate audit also compared
  the released theorems of BalanceLaw, TieCount, BalanceRankThree, the nine folders of version 1.8.0, the folder of
  version 1.9.0 and the two folders of version 1.10.0 with their pinned statements; it did not cover the other
  folders of earlier versions.
- **DeficitIdentity.** DeficitIdentity/ treats positive real vectors indexed by a finite set together with finitely many
  monomial relations `Rel` (a monomial equal to a sum of monomials). `DeficitIdentity.deficit_identity`, under the two
  hypotheses Σ w = 1 and 2 share(F) − 2 w = Σ_ρ λ_ρ a_ρ, writes the gap G_w(F) − G_w(x) as K(F, x) + Σ_ρ λ_ρ B_ρ(F, x);
  `K_eq_kl` and `B_eq_kl` identify K and B_ρ as Kullback–Leibler divergences, `K_nonneg` and `B_nonneg` give their signs,
  and `G_le_of_lam_nonneg` and `least_share_le` are the consequences when every λ_ρ ≥ 0. No frame, sign class or cell
  appears in these statements, and nothing about which frames satisfy the hypotheses is formalized. Some of the
  counterexamples in `Hypotheses.lean` rest on Lean's conventions (log 0 = 0, division by zero is zero) and are not
  statements about frames.
- **RelationAMGM.** RelationAMGM/ formalizes the certificate inequality: `RelationAMGM.certified_bound` gives C m^d ≤ H
  from weighted AM–GM on the size line (`size_step`) and on each monomial relation (`relation_step`), combined in
  `log_bound`; `share_bound` is its form for d = 2 and c = 1. The certificate inequality is formally verified; no
  certificate, no program that checks certificates and no bound obtained from one is formalized here. `sharp_example`
  computes the constant C = 3 for three variables with no relation and uniform weights; that the inequality is then
  attained is shown in `Controls.lean` (`RelationAMGMControls.satisfiable`, and with a relation in use,
  `RelationAMGMControls.satisfiable_active`), which is audited but not released. (The docstring of `sharp_example` reads "The bound is attained"; the theorem itself
  states only that the constant is 3.) Some checks in `Hypotheses.lean` rest on log 0 = 0 in Lean and are not
  statements about frames.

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

The folders of versions 1.8.0 and 1.9.0 have no README of their own; their released names are those of their pinned
`Statement.lean`. The results Frames37, RectangularCB, TwoRow, Eight, Symmetry2n, SharpMoment38 and SharpMoment39
are not results of that paper; their Lean names are listed in `Frames37/README.md`, `RectangularCB/README.md`,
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
- **The nine folders of version 1.8.0.** As for Frames36: each `Statement.lean` states the released theorems with a
  `sorry` placeholder. In SpinorValue, CenteredCodimTwo, StripErasure, RealFlagThree, TwoRowOrder, FriedmanSaddle,
  FlagThree and CenteredTwoRow each released theorem of `Release.lean` is tied to its pinned statement by `rfl` on its
  type; in SimplexRecursion `Release.lean` restates each pinned theorem word for word.
- **The folder of version 1.9.0.** As for Frames36: its `Statement.lean` states the released theorems with a
  `sorry` placeholder, and each released theorem of `Release.lean` is restated word for word and tied to its pinned
  statement by `rfl` on its type. The checks of which hypotheses are needed (`Hypotheses.lean`, `Controls.lean`) are proved and printed by
  `AxiomAudit.lean`, but not released and not tied. `#print axioms` shows only the three standard axioms for every
  name these audit files print; they print no pinned name.
- **The two folders of version 1.10.0.** As for Frames36: each `Statement.lean` states the released theorems with a
  `sorry` placeholder, and each released theorem of `Release.lean` is restated word for word and tied to its pinned
  statement by `rfl` on its type, with the same universe levels named on both sides. The checks of which hypotheses
  are needed (`Hypotheses.lean`, `Controls.lean`) are proved and printed by `AxiomAudit.lean`, but not released and
  not tied. `#print axioms` shows only the three standard axioms for every name these audit files print; they print
  no pinned name.
- **Uniqueness, ETF6, Five, Unbiased, PrimeFourier, Paley.** These folders have no separate statement file; their
  theorems are stated in their own modules, with the definitions of the pinned files where they use them.

## Known build warnings
The build prints 163 "declaration uses `sorry`" warnings: six from `Frames36/Statement.lean`, two from `FramesTau/Statement.lean`, 6 from `BalanceLaw/Statement.lean`, 2 from `TieCount/RankTwoStatement.lean`, 6 from `TieCount/Statement.lean`, 11 from `BalanceRankThree/Statement.lean`, 12 from `SpinorValue/Statement.lean`, 12 from `CenteredCodimTwo/Statement.lean`, 13 from `StripErasure/Statement.lean`, 9 from `RealFlagThree/Statement.lean`, 13 from `TwoRowOrder/Statement.lean`, 13 from `FriedmanSaddle/Statement.lean`, 9 from `FlagThree/Statement.lean`, 12 from `CenteredTwoRow/Statement.lean`, 14 from `SimplexRecursion/Statement.lean`, 8 from `FrameDeletion/Statement.lean`, 9 from `DeficitIdentity/Statement.lean`, 6 from `RelationAMGM/Statement.lean`. They come only from these pinned statement files, whose statement declarations keep a
`sorry` placeholder by design (see "What pinned means" above); no other file prints one. No released theorem depends on
them: the axiom audit prints the axioms of every released theorem and of the lemmas behind it, and `ci/audit_check.py`
requires exactly the listed axioms for each name (only propext, Classical.choice and Quot.sound, or a subset), and
`sorryAx` only for the pinned statement names (`Frames36.minor_bound`, `Frames36.MC36`, `FramesTau.tau_bound`,
`FramesTau.F0_tau`, and the pinned names of BalanceLaw and TieCount). The pinned names of BalanceRankThree and of the folders of versions 1.9.0 and 1.10.0 are
not printed.

The build also prints linter warnings: unused tactics and "this tactic is never executed" in `Frames36/Attain.lean`
(generated proofs), unused simp arguments, unused variable names in `FramesTau/WeightedFivePointCore.lean`, and one
`push_neg` deprecation. They do not affect the proofs (the kernel checks every proof; the axiom audit is the check of
record). The build check does not ignore them: `ci/warning_baseline.tsv` pins their exact count per file and message,
and any new or extra warning fails the check. Of the folders added after version 1.0, Symmetry2n, SharpMoment38,
SharpMoment39 and Antiprism8 also print linter warnings of these kinds (unused simp arguments, unused variable
names, unused tactics); they are pinned in the same baseline. BalanceRankThree prints one, for the hypothesis `hF` of
`gl_invariant`, which its proof does not use. Of the folders of version 1.8.0, CenteredCodimTwo, CenteredTwoRow and StripErasure print linter warnings of these kinds; they are pinned in the same baseline. StripErasure also prints one for a deprecated import in its statement file. Of the folders of version 1.9.0, only FrameDeletion prints a warning other than `sorry`: one for a deprecated import in its statement file, pinned in the same baseline.

## Layout
```
lean-toolchain, lakefile.toml   one shared pin: Lean v4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (tag v4.33.1)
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
SpinorValue/                    the flat pure spinor: largest least share 1/2^(n − 1)
CenteredCodimTwo/               centered real r × (r + 2) frames: the value 12/(n²(n² − 1))
StripErasure/                   worst-case erasures of real frames and thin slabs
RealFlagThree/                  real full flags of ℝ³: the value 1/16
TwoRowOrder/                    2/n³ ≤ M_C(2,n) ≤ 16(n − 1)/n⁴
FriedmanSaddle/                 a saddle point of the squared Grassmannian likelihood at d = 3, n = 6
FlagThree/                      complex full flags of ℂ³: the value 1/9
CenteredTwoRow/                 centered real 2 × n frames: the power-of-two law
SimplexRecursion/               lower endpoints of the rank-r frame window, conditional on five pen inputs
FrameDeletion/                  deleting a column of a real k × (n + 1) matrix: the least share
DeficitIdentity/                the deficit identity under monomial relations
RelationAMGM/                   the certificate inequality C m^d ≤ H by weighted AM–GM
ci/                             the build check (with the warning baseline) and the axiom audit
CHANGELOG.md                    what each version added
SHA256SUMS                      the sha256 of every other file of the library, except the build workflow (.github/)
LICENSE, NOTICE                 Apache-2.0
```
Each folder of versions 1.0 to 1.7 has an `AxiomAudit.lean` (FramesTau also `AxiomAudit2.lean`, FramesCeiling also
`Real/AxiomAudit.lean`, Symmetry2n also `Audit.lean`, BalanceLaw and TieCount also `AxiomAuditPins.lean`). Of the
folders of version 1.8.0, CenteredCodimTwo, StripErasure and TwoRowOrder have an `AxiomAudit.lean`, and the other
six an `AxiomAuditRelease.lean`, which prints the axioms of every released theorem of the folder. The folder of
version 1.9.0 and each folder of version 1.10.0 have an `AxiomAudit.lean`.

## Build and check
```
sha256sum -c SHA256SUMS
lake exe cache get
LIBS="Frames36 FramesTau Frames37 RectangularCB FramesCeiling BaseFive DualFive Uniqueness Local37 ETF6 Five Unbiased PrimeFourier Paley TwoRow Strict37 Eight Symmetry2n SharpMoment38 SharpMoment39 DeletionMono TwoRowLower Antiprism8 Transfer38 BalanceLaw TieCount BalanceRankThree SpinorValue CenteredCodimTwo StripErasure RealFlagThree TwoRowOrder FriedmanSaddle FlagThree CenteredTwoRow SimplexRecursion FrameDeletion DeficitIdentity RelationAMGM"
lake build $LIBS 2>&1 | tee build.log
find $LIBS -name '*.lean' | LC_ALL=C sort | sed 's#\.lean$##; s#/#.#g' > modules.txt
bash ci/check_build.sh build.log modules.txt
for f in $(find $LIBS -name 'AxiomAudit*.lean' | LC_ALL=C sort) Symmetry2n/Audit.lean; do lake env lean "$f"; done 2>&1 | tee audit.log
python3 -I ci/audit_check.py audit.log
```
- `sha256sum -c SHA256SUMS` checks every file except the build workflow (`.github/`), the thirty-four pinned statement
  files included, before anything is built.
- `ci/check_build.sh` requires that every module is built, that there are no errors, that `sorry` appears only in
  the pinned statements of Frames36, FramesTau, BalanceLaw, TieCount, BalanceRankThree, the nine folders of
  version 1.8.0, the one of version 1.9.0 and the two of version 1.10.0 (with fixed counts), and that the warnings equal
  `ci/warning_baseline.tsv`.
- `ci/audit_check.py` compares every `#print axioms` line with one expected table.

## License
Apache-2.0 (LICENSE, NOTICE).
