"""FramesLean: check the `#print axioms` output of the library's audit files against one expected table.
The audit files are the AxiomAudit*.lean files of the library folders (the README's "Build and check" section),
elaborated with `lake env lean` into one log. Exit 0 only if every expected name is printed with the expected axioms
(every time it is printed), nothing unexpected is printed, and no ofReduceBool / trustCompiler appears.
  exact:  exactly the listed axioms (the three standard axioms; a few lemmas use a subset of them);
  has:    must include sorryAx (a pinned statement keeps its own `sorry`: the audit's built-in check).
  python3 -I ci/audit_check.py LOG
"""
import re
import sys

STD = {'propext', 'Classical.choice', 'Quot.sound'}
EXPECT = {}
# Frames36: the 1/24 bound (both forms), the two-MUB attainment, the 3 x 6 Cauchy-Binet identity and M_C(3,6) = 1/24.
for _n in ('Frames36.Release.minor_bound', 'Frames36.Release.minor_bound_min', 'Frames36.Release.F0_parseval',
           'Frames36.Release.F0_ge', 'Frames36.Release.F0_sum', 'Frames36.Release.cauchyBinet',
           'Frames36.Release.MC36'):
    EXPECT[_n] = ('exact', STD)
EXPECT['Frames36.minor_bound'] = ('has', 'sorryAx')
EXPECT['Frames36.MC36'] = ('has', 'sorryAx')
# FramesTau: tau(F) <= 1/2 - 1/sqrt 6 for complex 3 x 6 Parseval frames, attained by F0.
for _n in ('FramesTau.Release.tau_bound', 'FramesTau.qf_eq', 'FramesTau.tau_star_spec', 'FramesTau.Release2.F0_tau'):
    EXPECT[_n] = ('exact', STD)
EXPECT['FramesTau.tau_bound'] = ('has', 'sorryAx')
EXPECT['FramesTau.F0_tau'] = ('has', 'sorryAx')
# Frames37: the (7,3) frame attains 1/49, so M_C(3,7) >= 1/49 (the upper bound is not formalized here). No sorry anywhere.
for _n in ('all_ge', 'minN_eq', 'value_classes', 'multiplicities', 'sum_eq_one', 'attainment', 'equal_norm',
           'equiangular', 'fourier_entry', 'conj_e', 'scale_prod', 'row_orthogonality', 'parseval', 'period_sum',
           'period_prod', 'gram_difference', 'gram_diag', 'gram_edge', 'gram_reverse', 'gram_minor', 'minor_value',
           'MC37_bddAbove', 'MC37_nonempty', 'MC37_lower', 'Release.attainment', 'Release.F_parseval', 'Release.F_ge',
           'Release.F_sum', 'Release.MC37_nonempty', 'Release.MC37_bddAbove', 'Release.MC37_lower', 'tripleN_eq',
           'triples_nonempty', 'class_counts', 'cycle_lines', 'fano_incidence'):
    EXPECT['Frames37.' + _n] = ('exact', STD)
# RectangularCB: rectangular Cauchy-Binet, its complex corollaries and the 3 x 6 specialization. No sorry anywhere.
for _n in ('cauchyBinet36', 'sum_normSq', 'sum_normSq_parseval', 'det_mul_embeddings', 'det_mul',
           'enumerate_injective', 'enumerate_surjective', 'enumeration_apply'):
    EXPECT['RectangularCB.' + _n] = ('exact', STD)

# FramesCeiling (with Real), BaseFive, DualFive: the five-sixths ceiling over C and R, M_C(2,5) = M_C(3,5) = 1/12. No sorry anywhere.
for _n in ('CeilingProof.min_le', 'CeilingProof.le_min', 'CeilingProof.floor_injective',
           'CeilingProof.coordinate_parseval', 'CeilingProof.floors_nonempty', 'CeilingProof.floor_le_one',
           'CeilingProof.floors_bddAbove', 'CeilingProof.floor_equivalence', 'CeilingProof.sup_bridge',
           'CeilingProof.mass_eq_sum', 'CeilingProof.minor_le_mass', 'CeilingProof.floor_le_mass',
           'CeilingProof.minor_left', 'CeilingProof.whiten', 'CeilingProof.normalize_floor',
           'CeilingProof.complete_rows', 'CeilingProof.link_transfer', 'CeilingProof.energy_sum',
           'CeilingProof.large_column', 'CeilingProof.deletion_mass', 'CeilingProof.deletion',
           'CeilingProof.complementary_blocks', 'CeilingProof.complementary_frame', 'CeilingProof.dual',
           'CeilingProof.base_two', 'CeilingProof.link', 'CeilingProof.at_rank', 'CeilingProof.complex_ceiling',
           'CeilingProof.complex_floor_ceiling', 'CeilingProof.complex_sup_ceiling',
           'FramesCeiling.Release.complex_ceiling', 'FramesCeiling.Release.complex_floor_ceiling',
           'FramesCeiling.Release.complex_sup_ceiling', 'FramesCeiling.Release.real_ceiling',
           'FramesCeiling.Release.real_floor_ceiling', 'FramesCeiling.Release.real_sup_ceiling',
           'RealCeilingProof.embed_gram', 'RealCeilingProof.embed_parseval', 'RealCeilingProof.embed_minor',
           'RealCeilingProof.embed_min', 'RealCeilingProof.embed_floor', 'RealCeilingProof.bddAbove',
           'RealCeilingProof.real_of_complex', 'RealCeilingProof.real_ceiling', 'RealCeilingProof.real_floor_ceiling',
           'RealCeilingProof.real_sup_ceiling', 'BaseFive.D_symm', 'BaseFive.D_diag', 'BaseFive.minor_pair',
           'BaseFive.ordered_sum', 'BaseFive.homogeneous', 'BaseFive.upper', 'BaseFive.W_parseval',
           'BaseFive.triple_factor', 'BaseFive.W_floor', 'BaseFive.Release.min_le', 'BaseFive.Release.attainment',
           'BaseFive.Release.pointwise', 'BaseFive.Release.feasible_upper', 'BaseFive.Release.attained_floor',
           'BaseFive.Release.nonempty', 'BaseFive.Release.bddAbove', 'BaseFive.Release.exact_value',
           'DualFive.attained_floor', 'DualFive.upper', 'DualFive.pointwise', 'DualFive.attainment',
           'DualFive.nonempty', 'DualFive.bddAbove', 'DualFive.exact_value'):
    EXPECT[_n] = ('exact', STD)

# Uniqueness: two unbiased bases attain both optima; equal norms and the link matching at an optimizer. No sorry anywhere.
for _n in ('Uniqueness.witness_in_orbit', 'Uniqueness.link_lb', 'Uniqueness.equal_energy_of_minor',
           'Uniqueness.eig_closed', 'Uniqueness.box_closed', 'Uniqueness.minor_of_closed_box',
           'Uniqueness.triple_floor', 'Uniqueness.minor_optimal_of_tau_and_equal_energy', 'Uniqueness.unit_at_two',
           'Uniqueness.unit_at_three', 'Uniqueness.pasch_det', 'Uniqueness.two_triple_chart',
           'Uniqueness.orbit_attains', 'Uniqueness.no_collision', 'Uniqueness.same_side_floor',
           'Uniqueness.five_point_matching', 'Uniqueness.optimizer_links'):
    EXPECT[_n] = ('exact', STD)

# Local37: the local statement at the (7,3) ETF; ChartCertificate is a hypothesis of local_theorem, not an axiom. No sorry anywhere.
for _n in ('Local37.closest', 'Local37.chord_trace', 'Local37.overlap_lower', 'Local37.graph_det_lower',
           'Local37.resolution', 'Local37.graph_exists', 'Local37.radius_bound', 'Local37.chart_zero',
           'Local37.strict_minor', 'Local37.phase_real', 'Local37.horizontal_of_max', 'Local37.orbit_value',
           'Local37.local_theorem', 'Local37.gram_simplex', 'Local37.pack_zero', 'Local37.packed_entries',
           'Local37.packed_simplex', 'Local37.continuous_phased', 'Local37.continuous_chord', 'Local37.maximum_overlap',
           'Local37.eval_fin_sum', 'Local37.repunit_div', 'Local37.checked_bounds', 'Local37.cross_zero',
           'Local37.complement_parseval', 'Local37.frob_entries', 'Local37.chart_gram', 'Local37.normalization',
           'Local37.phases_comp', 'Local37.phases_one', 'Local37.phase_cross', 'Local37.phase_min',
           'Local37.phase_left', 'Local37.unitary_min', 'Local37.label_cross', 'Local37.label_parseval',
           'Local37.label_undo', 'Local37.label_dist', 'Local37.label_min'):
    EXPECT[_n] = ('exact', STD)
EXPECT['Local37.checked_entry'] = ('exact', {'Quot.sound', 'propext'})
EXPECT['Local37.eval_sub'] = ('exact', {'Quot.sound', 'propext'})
EXPECT['Local37.eval_add'] = ('exact', {'propext'})
EXPECT['Local37.eval_mul'] = ('exact', {'propext'})
EXPECT['Local37.digit_shift'] = ('exact', {'propext'})
EXPECT['Local37.digit_bits'] = ('exact', {'propext'})
EXPECT['Local37.eval_decode'] = ('exact', {'Quot.sound', 'propext'})
EXPECT['Local37.repunit_formula'] = ('exact', {'Quot.sound', 'propext'})
EXPECT['Local37.eval_ones'] = ('exact', {'propext'})
EXPECT['Local37.eval_unique'] = ('exact', {'Quot.sound', 'propext'})
EXPECT['Local37.digit_uniform'] = ('exact', {'Quot.sound', 'propext'})

# ETF6, Five, Unbiased, PrimeFourier, Paley: the exact frame quantities. No sorry anywhere.
for _n in ('ETF6.checked_pairs', 'ETF6.checked_real', 'ETF6.check_sound', 'ETF6.gram_formula', 'ETF6.comparison',
           'ETF6.atNode0', 'ETF6.atNode1', 'ETF6.atNode2', 'ETF6.atNode3', 'ETF6.atNode4', 'ETF6.atNode5',
           'ETF6.atNode6', 'ETF6.atNode7', 'ETF6.atNode8', 'ETF6.atNode9', 'ETF6.atNode10', 'ETF6.atNode11',
           'ETF6.atNode12', 'ETF6.atNode13', 'ETF6.atNode14', 'ETF6.atNode15', 'ETF6.atNode16', 'ETF6.atNode17',
           'ETF6.atNode18', 'ETF6.atNode19', 'ETF6.atNode20', 'ETF6.atNode21', 'ETF6.complete_tree',
           'ETF6.conference_triangle', 'ETF6.negative_triangle', 'ETF6.normalized_triangle', 'ETF6.coeff_pos',
           'ETF6.coeff_sq', 'ETF6.seidel_facts', 'ETF6.etf_triangle', 'ETF6.forms_correct', 'ETF6.targets_correct',
           'ETF6.reindex_six', 'ETF6.opposite_pairs', 'ETF6.verified0', 'ETF6.verified1', 'ETF6.verified2',
           'ETF6.verified3', 'ETF6.verified4', 'ETF6.verified5', 'ETF6.verified6', 'ETF6.verified7', 'ETF6.verified40',
           'ETF6.verified41', 'ETF6.verified42', 'ETF6.verified43', 'ETF6.verified44', 'ETF6.verified8',
           'ETF6.verified9', 'ETF6.verified10', 'ETF6.verified11', 'ETF6.verified12', 'ETF6.verified13',
           'ETF6.verified14', 'ETF6.verified15', 'ETF6.verified16', 'ETF6.verified17', 'ETF6.verified18',
           'ETF6.verified19', 'ETF6.verified20', 'ETF6.verified21', 'ETF6.verified22', 'ETF6.verified23',
           'ETF6.verified24', 'ETF6.verified25', 'ETF6.verified26', 'ETF6.verified27', 'ETF6.verified28',
           'ETF6.verified29', 'ETF6.verified30', 'ETF6.verified31', 'ETF6.verified32', 'ETF6.verified33',
           'ETF6.verified34', 'ETF6.verified35', 'ETF6.verified36', 'ETF6.verified37', 'ETF6.verified38',
           'ETF6.verified39', 'Five.saturation', 'FiveCensus.size0', 'FiveCensus.size1', 'FiveCensus.size2',
           'FiveCensus.size3', 'FiveCensus.size4', 'FiveCensus.size5', 'FiveCensus.spectrum_checked',
           'FiveCensus.sorted_covers', 'FiveCensus.enumerated', 'FiveCensus.primitive', 'FiveCensus.char_add',
           'FiveCensus.char_unit', 'FiveCensus.char_sub', 'FiveCensus.char_real', 'Five.dephased_classification',
           'Five.classification', 'Five.moment_dual', 'FiveCensus.det_evaluate', 'FiveCensus.norm_evaluate',
           'Five.vanishing_five', 'Five.orthomorphisms', 'FiveCensus.fourier_floor', 'FiveCensus.exact_unbiased_five',
           'Five.expansion', 'Five.recurrence', 'Five.saturated_moments', 'Five.equal_phases', 'Five.fifth_roots',
           'Unbiased.exact_two', 'Unbiased.exact_three', 'Unbiased.exact_four', 'Unbiased.exact_five',
           'Unbiased.four_dephased', 'Unbiased.dimension_four', 'Unbiased.paired_minor', 'Unbiased.reindex_volume',
           'Unbiased.paired_spectrum', 'Unbiased.dimension_three', 'Unbiased.dimension_two',
           'PrimeFourier.binomial_det_ne_zero', 'PrimeFourier.alternant_factor', 'PrimeFourier.at_one',
           'PrimeFourier.prime_fourier_minor', 'PrimeFourier.finite_border', 'PrimeFourier.border_floor_finite',
           'PrimeFourier.progression_floor', 'PrimeFourier.power_inj', 'PrimeFourier.power_primitive',
           'PrimeFourier.product_one_sub', 'PrimeFourier.squared_difference_product', 'PrimeFourier.integer_product',
           'PrimeFourier.norm_floor', 'PrimeFourier.minor_scale', 'PrimeFourier.progression_value',
           'PrimeFourier.exact_family', 'PrimeFourier.stable_floor', 'PrimeFourier.residue_floor',
           'PrimeFourier.stable_reference', 'PrimeFourier.reference_value', 'PrimeFourier.border_pivot',
           'PrimeFourier.paley_family', 'PrimeFourier.paley_relative_density', 'PrimeFourier.relative_density_limit',
           'PrimeFourier.square_or_neg', 'PrimeFourier.stable_invariant', 'PrimeFourier.invariant',
           'PrimeFourier.prime_dvd_eval_one', 'PrimeFourier.nonzero_specialization', 'PrimeFourier.consecutive_minor',
           'Paley.conference', 'Paley.census', 'Paley.det_gram_quad', 'Paley.minor_formula', 'Paley.distribution',
           'Paley.hermitian', 'Paley.idempotent', 'Paley.gram_trace', 'Paley.realization', 'Paley.paley_distribution'):
    EXPECT[_n] = ('exact', STD)
EXPECT['ETF6.distinct_vertices'] = ('exact', {'propext'})
EXPECT['ETF6.ordered_pair'] = ('exact', {'propext'})
EXPECT['ETF6.other_indices'] = ('exact', {'propext'})
EXPECT['PrimeFourier.stable_zeroRows'] = ('exact', {'Quot.sound', 'propext'})
EXPECT['PrimeFourier.stable_of_residue'] = ('exact', {'Quot.sound', 'propext'})
EXPECT['Paley.sign_skew'] = ('exact', {'Quot.sound', 'propext'})
EXPECT['Paley.sign_sq'] = ('exact', {'Quot.sound', 'propext'})

# TwoRow: complex 2 x n frames, M_C(2,n) for n = 2, 3, 4, 6, 12, bounds for 8 and 11, the equality counts. No sorry anywhere.
for _n in ('TwoRow.M_two', 'TwoRow.M_three', 'TwoRow.M_four', 'TwoRow.M_six', 'TwoRow.M_twelve', 'TwoRow.six_pointwise', 'TwoRow.twelve_pointwise', 'TwoRow.six_attained', 'TwoRow.twelve_attained', 'TwoRow.eight_lower', 'TwoRow.eight_upper', 'TwoRow.eleven_lower', 'TwoRow.eleven_upper', 'TwoRow.six_rigidity', 'TwoRow.twelve_rigidity', 'TwoRow.six_counts', 'TwoRow.twelve_counts', 'TwoRow.Release.M_two', 'TwoRow.Release.M_three', 'TwoRow.Release.M_four', 'TwoRow.Release.M_six', 'TwoRow.Release.M_twelve', 'TwoRow.Release.six_pointwise', 'TwoRow.Release.twelve_pointwise', 'TwoRow.Release.six_attained', 'TwoRow.Release.twelve_attained', 'TwoRow.Release.eight_lower', 'TwoRow.Release.eight_upper', 'TwoRow.Release.eleven_lower', 'TwoRow.Release.eleven_upper', 'TwoRow.Release.six_counts', 'TwoRow.Release.twelve_counts'):
    EXPECT[_n] = ('exact', STD)

# Strict37: every M_C(d,n) is attained (compactness). No sorry anywhere.
for _n in ('Strict37.compact_parseval', 'Strict37.continuous_minDet', 'Strict37.M_attained'):
    EXPECT[_n] = ('exact', STD)

# Eight: (4 - sqrt 2)/112 <= M_C(2,8) < 753/31250, the contact maximum and the reductions. No sorry anywhere.
for _n in ('Eight.global_bounds', 'Eight.strict_improvement', 'Eight.contact_maximum', 'Eight.global_iff', 'Eight.reduction', 'Eight.Release.global_bounds', 'Eight.Release.strict_improvement', 'Eight.Release.contact_maximum', 'Eight.Release.global_iff', 'Eight.Release.reduction', 'Eight.Release.M_attained'):
    EXPECT[_n] = ('exact', STD)

# Symmetry2n: Theorem A, the symmetry group of an optimal complex 2 x n frame. No sorry anywhere.
for _n in ('Symmetry2n.theoremA_groupBound', 'Symmetry2n.theoremA_noLargeRotation', 'Symmetry2n.theoremA_orbitBound', 'Symmetry2n.maximizerExists', 'Symmetry2n.Release.theoremA_groupBound', 'Symmetry2n.Release.theoremA_noLargeRotation', 'Symmetry2n.Release.theoremA_orbitBound', 'Symmetry2n.Release.maximizerExists'):
    EXPECT[_n] = ('exact', STD)

# SharpMoment38: the second moment of 3 x 3 minors, 3 x 8 (1/48, equality) and 3 x 9 (1/72). No sorry anywhere.
for _n in ('SharpMoment38.sharpMomentLowerBound', 'SharpMoment38.sharpMomentMin', 'SharpMoment38.sharpMomentEquality', 'SharpMoment38.momentNineMin', 'SharpMoment38.whitenedSICDeletion_attains', 'SharpMoment38.Release.sharpMomentLowerBound', 'SharpMoment38.Release.sharpMomentMin', 'SharpMoment38.Release.sharpMomentEquality', 'SharpMoment38.Release.momentNineMin', 'SharpMoment38.Release.whitenedSICDeletion_attains'):
    EXPECT[_n] = ('exact', STD)

# SharpMoment39: the 3 x 9 equality case (1/72 iff a scaled SIC) and J > 7/6 for n >= 10. No sorry anywhere.
for _n in ('SharpMoment39.momentNineEquality', 'SharpMoment39.momentTenStrict', 'SharpMoment39.scaledSIC_attains', 'SharpMoment39.Release.momentNineEquality', 'SharpMoment39.Release.momentTenStrict', 'SharpMoment39.Release.scaledSIC_attains'):
    EXPECT[_n] = ('exact', STD)

# DeletionMono and TwoRowLower: deletion monotonicity and floor; M_C(2,7) >= 1/(25+2 sqrt 5), the nine root and M_C(2,9) >= L9. No sorry anywhere.
for _n in ('DeletionMono.floor_step', 'DeletionMono.deletion_floor', 'DeletionMono.deletion_monotone', 'DeletionMono.Release.deletion_monotone', 'DeletionMono.Release.deletion_floor', 'TwoRowLower.seven_lower', 'TwoRowLower.nine_root', 'TwoRowLower.nine_lower', 'TwoRowLower.bipyramid', 'TwoRowLower.squares', 'TwoRowLower.Release.seven_lower', 'TwoRowLower.Release.nine_root', 'TwoRowLower.Release.nine_lower'):
    EXPECT[_n] = ('exact', STD)

# Antiprism8: the square-antiprism frame and M_C(2,8) >= (4 - sqrt 2)/112. No sorry anywhere.
for _n in ('Antiprism8.Release.antiprism_frame', 'Antiprism8.Release.eight_lower', 'Antiprism8.Proof.parseval', 'Antiprism8.Proof.floor', 'Antiprism8.phase_eq'):
    EXPECT[_n] = ('exact', STD)

# Transfer38: the (d, n) complement transfer; Theorem B from Theorem A as a hypothesis. No sorry anywhere.
for _n in ('Transfer38.Release.complement_five_three', 'Transfer38.Release.complement_three_five', 'Transfer38.Release.moment58_lower', 'Transfer38.Release.moment58_min', 'Transfer38.Release.moment58_equality', 'Transfer38.Release.M_compl', 'Transfer38.Release.five_eight', 'Transfer38.Release.rho_transfer', 'Transfer38.Release.pointwise_transfer', 'Transfer38.Release.TheoremB_of_A'):
    EXPECT[_n] = ('exact', STD)

# New in 1.7.0 (BalanceLaw, TieCount): the released theorems and the proved lemmas printed by each folder's
# AxiomAudit.lean have exactly the standard axioms; the pinned statements keep their own `sorry`.
EXPECT.update({
    'BalanceLaw.Nonvacuous.F12_not_balanced': ('exact', STD),
    'BalanceLaw.Nonvacuous.F12_not_localMax': ('exact', STD),
    'BalanceLaw.Nonvacuous.balance_hypotheses': ('exact', STD),
    'BalanceLaw.Nonvacuous.closed_hypotheses': ('exact', STD),
    'BalanceLaw.Nonvacuous.closed_vector': ('exact', STD),
    'BalanceLaw.Nonvacuous.compl_hypotheses': ('exact', STD),
    'BalanceLaw.Nonvacuous.leverage_hypotheses': ('exact', STD),
    'BalanceLaw.Release.average_all': ('exact', STD),
    'BalanceLaw.Release.exists_balanced_of_isLocalMaxOn': ('exact', STD),
    'BalanceLaw.Release.exists_closed_balance': ('exact', STD),
    'BalanceLaw.Release.leverage_eq_weight': ('exact', STD),
    'BalanceLaw.Release.oblique_compl': ('exact', STD),
    'BalanceLaw.Release.oblique_idempotent': ('exact', STD),
    'BalanceLaw.average_all': ('has', 'sorryAx'),
    'BalanceLaw.exists_balanced_of_isLocalMaxOn': ('has', 'sorryAx'),
    'BalanceLaw.exists_closed_balance': ('has', 'sorryAx'),
    'BalanceLaw.leverage_eq_weight': ('has', 'sorryAx'),
    'BalanceLaw.oblique_compl': ('has', 'sorryAx'),
    'BalanceLaw.oblique_idempotent': ('has', 'sorryAx'),
    'TieCount.Nonvacuous.closed_hypotheses': ('exact', STD),
    'TieCount.Nonvacuous.closed_one_row_fails': ('exact', STD),
    'TieCount.Nonvacuous.compl_hypotheses': ('exact', STD),
    'TieCount.Nonvacuous.corank_one_fails': ('exact', STD),
    'TieCount.Nonvacuous.free_bound_attained': ('exact', STD),
    'TieCount.Nonvacuous.free_hypotheses': ('exact', STD),
    'TieCount.Nonvacuous.leaf_hypotheses': ('exact', STD),
    'TieCount.Nonvacuous.local_max_hypotheses': ('exact', STD),
    'TieCount.Nonvacuous.one_row_fails': ('exact', STD),
    'TieCount.Nonvacuous.ties_F23': ('exact', STD),
    'TieCount.Nonvacuous.two_columns_fail': ('exact', STD),
    'TieCount.Nonvacuous.value_three': ('exact', STD),
    'TieCount.Proof.two_rows_balanced': ('exact', STD),
    'TieCount.Proof.two_rows_le': ('exact', STD),
    'TieCount.Release.closed_bound': ('exact', STD),
    'TieCount.Release.covered': ('exact', STD),
    'TieCount.Release.free_bound': ('exact', STD),
    'TieCount.Release.free_bound_compl': ('exact', STD),
    'TieCount.Release.leaves_on_one_set': ('exact', STD),
    'TieCount.Release.two_rows_balanced': ('exact', STD),
    'TieCount.Release.two_rows_le': ('exact', STD),
    'TieCount.Release.two_rows_local_max': ('exact', STD),
    'TieCount.closed_bound': ('has', 'sorryAx'),
    'TieCount.covered': ('has', 'sorryAx'),
    'TieCount.free_bound': ('has', 'sorryAx'),
    'TieCount.free_bound_compl': ('has', 'sorryAx'),
    'TieCount.leaves_on_one_set': ('has', 'sorryAx'),
    'TieCount.two_rows_balanced': ('has', 'sorryAx'),
    'TieCount.two_rows_le': ('has', 'sorryAx'),
    'TieCount.two_rows_local_max': ('has', 'sorryAx'),
})

# New in 1.7.0 (BalanceRankThree): the released theorems, the controls and the hypothesis checks printed by
# BalanceRankThree/AxiomAudit.lean have exactly the standard axioms.
EXPECT.update({
    'BalanceRankThree.Controls.altWeight_average_ne': ('exact', STD),
    'BalanceRankThree.Controls.altWeight_isTieWeight': ('exact', STD),
    'BalanceRankThree.Controls.gl_invariant_hypotheses': ('exact', STD),
    'BalanceRankThree.Controls.hex_gram_det_ne_zero': ('exact', STD),
    'BalanceRankThree.Controls.leastShare_zero_mul': ('exact', STD),
    'BalanceRankThree.Controls.not_balanced_altWeight': ('exact', STD),
    'BalanceRankThree.Controls.not_gl_invariant_without_hG': ('exact', STD),
    'BalanceRankThree.Controls.not_hex_leastShare_73': ('exact', STD),
    'BalanceRankThree.Controls.not_hex_ties_larger': ('exact', STD),
    'BalanceRankThree.Controls.not_int_leastShare_off_by_one': ('exact', STD),
    'BalanceRankThree.Hypotheses.gl_invariant_without_hF': ('exact', STD),
    'BalanceRankThree.Hypotheses.normalization_iff': ('exact', STD),
    'BalanceRankThree.Hypotheses.not_parseval_reduction_hex': ('exact', STD),
    'BalanceRankThree.Release.exists_parseval_normalization': ('exact', STD),
    'BalanceRankThree.Release.gl_invariant': ('exact', STD),
    'BalanceRankThree.Release.hex_balanced': ('exact', STD),
    'BalanceRankThree.Release.hex_leastShare': ('exact', STD),
    'BalanceRankThree.Release.hex_lt_int': ('exact', STD),
    'BalanceRankThree.Release.hex_minor_ne_zero': ('exact', STD),
    'BalanceRankThree.Release.hex_ties': ('exact', STD),
    'BalanceRankThree.Release.hex_weight_unique': ('exact', STD),
    'BalanceRankThree.Release.int_leastShare': ('exact', STD),
    'BalanceRankThree.Release.not_sufficient': ('exact', STD),
    'BalanceRankThree.Release.parseval_reduction': ('exact', STD),
})

# New in 1.8.0: CenteredCodimTwo, StripErasure and TwoRowOrder (their AxiomAudit.lean) and SpinorValue, RealFlagThree,
# FriedmanSaddle, FlagThree, CenteredTwoRow, SimplexRecursion (their AxiomAuditRelease.lean): every printed name has
# exactly the standard axioms, except pinned statement names, which keep their own `sorry`.
EXPECT.update({
    'CenteredCodimTwo.Release.exists_frame_of_spacing': ('exact', STD),
    'CenteredCodimTwo.Release.exists_spacing': ('exact', STD),
    'CenteredCodimTwo.Release.fourFrame_spec': ('exact', STD),
    'CenteredCodimTwo.Release.gapBound_attained': ('exact', STD),
    'CenteredCodimTwo.Release.gapBound_eq_iff': ('exact', STD),
    'CenteredCodimTwo.Release.isGreatest_value': ('exact', STD),
    'CenteredCodimTwo.Release.least_eq_value_iff': ('exact', STD),
    'CenteredCodimTwo.Release.least_le_gapBound': ('exact', STD),
    'CenteredCodimTwo.Release.least_le_value': ('exact', STD),
    'CenteredCodimTwo.Release.minor_eq': ('exact', STD),
    'CenteredCodimTwo.Release.optimum_unique': ('exact', STD),
    'CenteredCodimTwo.Release.threeFrame_spec': ('exact', STD),
    'CenteredCodimTwoControls.attained_needs_hr': ('exact', STD),
    'CenteredCodimTwoControls.centering_needed': ('exact', STD),
    'CenteredCodimTwoControls.crossFrame_above': ('exact', STD),
    'CenteredCodimTwoControls.crossFrame_least': ('exact', STD),
    'CenteredCodimTwoControls.crossFrame_parseval': ('exact', STD),
    'CenteredCodimTwoControls.eleven_fails': ('exact', STD),
    'CenteredCodimTwoControls.fourFrame_least_ne': ('exact', STD),
    'CenteredCodimTwoControls.fourFrame_not_eighth': ('exact', STD),
    'CenteredCodimTwoControls.gapBound_needs_hatt': ('exact', STD),
    'CenteredCodimTwoControls.gapBound_no_rows': ('exact', STD),
    'CenteredCodimTwoControls.gapBound_one_two': ('exact', STD),
    'CenteredCodimTwoControls.gapFrame_centered': ('exact', STD),
    'CenteredCodimTwoControls.gapFrame_least': ('exact', STD),
    'CenteredCodimTwoControls.gapFrame_spacing': ('exact', STD),
    'CenteredCodimTwoControls.least_no_rows': ('exact', STD),
    'CenteredCodimTwoControls.perm_needed': ('exact', STD),
    'CenteredCodimTwoControls.satisfiable_enlarged': ('exact', STD),
    'CenteredCodimTwoControls.satisfiable_equal': ('exact', STD),
    'CenteredCodimTwoControls.sqrt_two': ('exact', STD),
    'CenteredCodimTwoControls.swapFrame_centered': ('exact', STD),
    'CenteredCodimTwoControls.swapFrame_gram': ('exact', STD),
    'CenteredCodimTwoControls.swapFrame_least': ('exact', STD),
    'CenteredCodimTwoControls.swapFrame_ne': ('exact', STD),
    'CenteredCodimTwoControls.threeFrame_spacing': ('exact', STD),
    'CenteredCodimTwoControls.threeVec_gaps': ('exact', STD),
    'CenteredCodimTwoControls.value_not_eleven': ('exact', STD),
    'CenteredCodimTwoHypotheses.attained_needs_hR': ('exact', STD),
    'CenteredCodimTwoHypotheses.centered_of_isSpacing': ('exact', STD),
    'CenteredCodimTwoHypotheses.denom_nonneg': ('exact', STD),
    'CenteredCodimTwoHypotheses.eq_iff_needs_hatt': ('exact', STD),
    'CenteredCodimTwoHypotheses.eq_iff_needs_hgap': ('exact', STD),
    'CenteredCodimTwoHypotheses.eq_iff_needs_hh': ('exact', STD),
    'CenteredCodimTwoHypotheses.flatFrame_least': ('exact', STD),
    'CenteredCodimTwoHypotheses.flatFrame_not_centered': ('exact', STD),
    'CenteredCodimTwoHypotheses.foldVec_neg_spacing': ('exact', STD),
    'CenteredCodimTwoHypotheses.foldVec_spacing': ('exact', STD),
    'CenteredCodimTwoHypotheses.gapBound_eq_iff_weaker': ('exact', STD),
    'CenteredCodimTwoHypotheses.gapBound_needs_hgap': ('exact', STD),
    'CenteredCodimTwoHypotheses.gapBound_two_three': ('exact', STD),
    'CenteredCodimTwoHypotheses.iff_needs_centered': ('exact', STD),
    'CenteredCodimTwoHypotheses.least_eq_value_of_gram': ('exact', STD),
    'CenteredCodimTwoHypotheses.least_le_gapBound_weaker': ('exact', STD),
    'CenteredCodimTwoHypotheses.least_zero': ('exact', STD),
    'CenteredCodimTwoHypotheses.minor_eq_weaker': ('exact', STD),
    'CenteredCodimTwoHypotheses.mirrorFrame_centered': ('exact', STD),
    'CenteredCodimTwoHypotheses.mirrorFrame_spacing': ('exact', STD),
    'CenteredCodimTwoHypotheses.swap_eq_bound': ('exact', STD),
    'CenteredCodimTwoHypotheses.unique_needs_hF': ('exact', STD),
    'CenteredCodimTwoHypotheses.unique_needs_hG': ('exact', STD),
    'CenteredTwoRow.Release.eq_regular_of_least_eq_nu': ('exact', STD),
    'CenteredTwoRow.Release.exists_isMaxOn': ('exact', STD),
    'CenteredTwoRow.Release.least_le_nu': ('exact', STD),
    'CenteredTwoRow.Release.least_lt_nu_of_two_pow': ('exact', STD),
    'CenteredTwoRow.Release.least_regFrame': ('exact', STD),
    'CenteredTwoRow.Release.no_signing_of_two_pow': ('exact', STD),
    'CenteredTwoRow.Release.nu_six': ('exact', STD),
    'CenteredTwoRow.Release.power_of_two_law': ('exact', STD),
    'CenteredTwoRow.Release.signing_iff': ('exact', STD),
    'CenteredTwoRow.Release.signing_of_odd_prime_dvd': ('exact', STD),
    'CenteredTwoRow.Release.sixFrame_spec': ('exact', STD),
    'CenteredTwoRow.Release.sup_lt_nu_of_two_pow': ('exact', STD),
    'FlagThree.Release.conj_fourier': ('exact', STD),
    'FlagThree.Release.exists_le': ('exact', STD),
    'FlagThree.Release.flat_of_max': ('exact', STD),
    'FlagThree.Release.fourier_coord': ('exact', STD),
    'FlagThree.Release.fourier_mem': ('exact', STD),
    'FlagThree.Release.minor_identity': ('exact', STD),
    'FlagThree.Release.phases_of_max': ('exact', STD),
    'FlagThree.Release.torus_invariant': ('exact', STD),
    'FlagThree.Release.value': ('exact', STD),
    'FriedmanSaddle.Release.Qsum_A0': ('exact', STD),
    'FriedmanSaddle.Release.along_J': ('exact', STD),
    'FriedmanSaddle.Release.along_W': ('exact', STD),
    'FriedmanSaddle.Release.critical': ('exact', STD),
    'FriedmanSaddle.Release.hess_negDef8': ('exact', STD),
    'FriedmanSaddle.Release.hess_nondegenerate': ('exact', STD),
    'FriedmanSaddle.Release.hessian': ('exact', STD),
    'FriedmanSaddle.Release.minor_values': ('exact', STD),
    'FriedmanSaddle.Release.not_extremum': ('exact', STD),
    'FriedmanSaddle.Release.not_localMax_L': ('exact', STD),
    'FriedmanSaddle.Release.second_J': ('exact', STD),
    'FriedmanSaddle.Release.second_W': ('exact', STD),
    'FriedmanSaddle.Release.tri_enum': ('exact', STD),
    'RealFlagThree.Release.eq_case': ('exact', STD),
    'RealFlagThree.Release.exists_le': ('exact', STD),
    'RealFlagThree.Release.gapPoint_mem': ('exact', STD),
    'RealFlagThree.Release.max_two_ties': ('exact', STD),
    'RealFlagThree.Release.minor_identity': ('exact', STD),
    'RealFlagThree.Release.tie_product': ('exact', STD),
    'RealFlagThree.Release.value': ('exact', STD),
    'RealFlagThree.Release.witness_mem': ('exact', STD),
    'RealFlagThree.Release.witness_ties': ('exact', STD),
    'SimplexRecursion.Release.rank_eight': ('exact', STD),
    'SimplexRecursion.Release.rank_eight_exact': ('exact', STD),
    'SimplexRecursion.Release.rank_five': ('exact', STD),
    'SimplexRecursion.Release.rank_five_exact': ('exact', STD),
    'SimplexRecursion.Release.rank_four': ('exact', STD),
    'SimplexRecursion.Release.rank_four_exact': ('exact', STD),
    'SimplexRecursion.Release.rank_nine': ('exact', STD),
    'SimplexRecursion.Release.rank_nine_exact': ('exact', STD),
    'SimplexRecursion.Release.rank_seven': ('exact', STD),
    'SimplexRecursion.Release.rank_seven_exact': ('exact', STD),
    'SimplexRecursion.Release.rank_seven_plain': ('exact', STD),
    'SimplexRecursion.Release.rank_seven_plain_exact': ('exact', STD),
    'SimplexRecursion.Release.rank_six': ('exact', STD),
    'SimplexRecursion.Release.rank_six_exact': ('exact', STD),
    'SimplexRecursion.Sharp.const_fails': ('exact', STD),
    'SimplexRecursion.Sharp.eight_exact_iff': ('exact', STD),
    'SimplexRecursion.Sharp.eight_lower_iff': ('exact', STD),
    'SimplexRecursion.Sharp.eight_pair_iff': ('exact', STD),
    'SimplexRecursion.Sharp.five_exact_iff': ('exact', STD),
    'SimplexRecursion.Sharp.five_lower_iff': ('exact', STD),
    'SimplexRecursion.Sharp.five_pair_iff': ('exact', STD),
    'SimplexRecursion.Sharp.four_exact_iff': ('exact', STD),
    'SimplexRecursion.Sharp.four_lower_iff': ('exact', STD),
    'SimplexRecursion.Sharp.four_pair_iff': ('exact', STD),
    'SimplexRecursion.Sharp.nine_exact_iff': ('exact', STD),
    'SimplexRecursion.Sharp.nine_lower_iff': ('exact', STD),
    'SimplexRecursion.Sharp.nine_pair_iff': ('exact', STD),
    'SimplexRecursion.Sharp.seven_exact_iff': ('exact', STD),
    'SimplexRecursion.Sharp.seven_lower_iff': ('exact', STD),
    'SimplexRecursion.Sharp.seven_needs_plane': ('exact', STD),
    'SimplexRecursion.Sharp.seven_pair_iff': ('exact', STD),
    'SimplexRecursion.Sharp.seven_plain_exact_iff': ('exact', STD),
    'SimplexRecursion.Sharp.seven_plain_lower_iff': ('exact', STD),
    'SimplexRecursion.Sharp.seven_plain_pair_iff': ('exact', STD),
    'SimplexRecursion.Sharp.six_exact_iff': ('exact', STD),
    'SimplexRecursion.Sharp.six_lower_iff': ('exact', STD),
    'SimplexRecursion.Sharp.six_pair_iff': ('exact', STD),
    'SpinorValue.Release.act_anticomm': ('exact', STD),
    'SpinorValue.Release.adjoint': ('exact', STD),
    'SpinorValue.Release.annihilator_card_le': ('exact', STD),
    'SpinorValue.Release.car': ('exact', STD),
    'SpinorValue.Release.card_evens': ('exact', STD),
    'SpinorValue.Release.exists_share_le': ('exact', STD),
    'SpinorValue.Release.flat_annih': ('exact', STD),
    'SpinorValue.Release.flat_isEven': ('exact', STD),
    'SpinorValue.Release.flat_pure': ('exact', STD),
    'SpinorValue.Release.flat_share': ('exact', STD),
    'SpinorValue.Release.share_sum': ('exact', STD),
    'SpinorValue.Release.value': ('exact', STD),
    'StripErasure.Controls.bigFrame_least': ('exact', STD),
    'StripErasure.Controls.ceiling_hypotheses': ('exact', STD),
    'StripErasure.Controls.ceiling_needs_parseval': ('exact', STD),
    'StripErasure.Controls.ceiling_needs_two_le': ('exact', STD),
    'StripErasure.Controls.cube_one_two': ('exact', STD),
    'StripErasure.Controls.cube_two_three': ('exact', STD),
    'StripErasure.Controls.eigenvalue_needs_one_le': ('exact', STD),
    'StripErasure.Controls.endPoints_cube': ('exact', STD),
    'StripErasure.Controls.endPoints_width': ('exact', STD),
    'StripErasure.Controls.farPoints_width': ('exact', STD),
    'StripErasure.Controls.flatSix_least': ('exact', STD),
    'StripErasure.Controls.flatSix_parseval': ('exact', STD),
    'StripErasure.Controls.frame_needs_cube': ('exact', STD),
    'StripErasure.Controls.no_two_by_one': ('exact', STD),
    'StripErasure.Controls.one_sigma': ('exact', STD),
    'StripErasure.Controls.parseval_two_eight': ('exact', STD),
    'StripErasure.Controls.sig_ceiling_needs_two_le': ('exact', STD),
    'StripErasure.Controls.slab_needs_one_le': ('exact', STD),
    'StripErasure.Controls.triFrame_ne_half': ('exact', STD),
    'StripErasure.Controls.w_one_one': ('exact', STD),
    'StripErasure.Controls.w_zero': ('exact', STD),
    'StripErasure.Controls.width_hypotheses': ('exact', STD),
    'StripErasure.Controls.width_needs_hd': ('exact', STD),
    'StripErasure.Controls.width_needs_hn': ('exact', STD),
    'StripErasure.Controls.zeroColumn_column': ('exact', STD),
    'StripErasure.Controls.zeroColumn_least': ('exact', STD),
    'StripErasure.Controls.zeroColumn_parseval': ('exact', STD),
    'StripErasure.Hypotheses.ceiling_needs_columns': ('exact', STD),
    'StripErasure.Hypotheses.ceiling_pointwise_all': ('exact', STD),
    'StripErasure.Hypotheses.exists_frame_ge_width_all': ('exact', STD),
    'StripErasure.Hypotheses.pointWidth_dim_zero': ('exact', STD),
    'StripErasure.Hypotheses.pointWidth_eq_zero_of_repeat_all': ('exact', STD),
    'StripErasure.Hypotheses.sig_le_ceiling_all': ('exact', STD),
    'StripErasure.Hypotheses.two_rows_order_all': ('exact', STD),
    'StripErasure.Hypotheses.w_one_pos': ('exact', STD),
    'StripErasure.Hypotheses.w_one_zero_false': ('exact', STD),
    'StripErasure.Release.ceiling_pointwise': ('exact', STD),
    'StripErasure.Release.exists_frame_ge_width': ('exact', STD),
    'StripErasure.Release.leastSq_isLeast_eigenvalue': ('exact', STD),
    'StripErasure.Release.parseval_nonempty': ('exact', STD),
    'StripErasure.Release.pointWidth_eq_zero_of_repeat': ('exact', STD),
    'StripErasure.Release.sig_attained': ('exact', STD),
    'StripErasure.Release.sig_le_ceiling': ('exact', STD),
    'StripErasure.Release.sigma_le_width': ('exact', STD),
    'StripErasure.Release.slabWidth_attained': ('exact', STD),
    'StripErasure.Release.strip_theorem': ('exact', STD),
    'StripErasure.Release.triFrame_spec': ('exact', STD),
    'StripErasure.Release.two_rows_order': ('exact', STD),
    'StripErasure.Release.w_one': ('exact', STD),
    'TwoRowOrder.Controls.M_one': ('exact', STD),
    'TwoRowOrder.Controls.cap_packing_satisfiable': ('exact', STD),
    'TwoRowOrder.Controls.least_le_satisfiable': ('exact', STD),
    'TwoRowOrder.Controls.least_tetra': ('exact', STD),
    'TwoRowOrder.Controls.least_two_one': ('exact', STD),
    'TwoRowOrder.Controls.not_M_bounds_one': ('exact', STD),
    'TwoRowOrder.Controls.not_cap_packing_without_hsep': ('exact', STD),
    'TwoRowOrder.Controls.not_cap_packing_without_hu': ('exact', STD),
    'TwoRowOrder.Controls.not_cap_packing_without_nonneg': ('exact', STD),
    'TwoRowOrder.Controls.not_exists_frame_one': ('exact', STD),
    'TwoRowOrder.Controls.not_least_le_average_without_hF': ('exact', STD),
    'TwoRowOrder.Controls.not_least_le_eight': ('exact', STD),
    'TwoRowOrder.Controls.not_least_le_without_hF': ('exact', STD),
    'TwoRowOrder.Controls.not_sum_minors_through_without_hF': ('exact', STD),
    'TwoRowOrder.Controls.not_tetraFrame_fifth': ('exact', STD),
    'TwoRowOrder.Controls.parseval_one_empty': ('exact', STD),
    'TwoRowOrder.Controls.pole_unit': ('exact', STD),
    'TwoRowOrder.Hypotheses.cap_packing_without_upper': ('exact', STD),
    'TwoRowOrder.Hypotheses.volume_cone_ge_neg': ('exact', STD),
    'TwoRowOrder.Release.M_attained': ('exact', STD),
    'TwoRowOrder.Release.M_bounds': ('exact', STD),
    'TwoRowOrder.Release.M_two': ('exact', STD),
    'TwoRowOrder.Release.bloch_dot_self': ('exact', STD),
    'TwoRowOrder.Release.bloch_surjective': ('exact', STD),
    'TwoRowOrder.Release.cap_packing': ('exact', STD),
    'TwoRowOrder.Release.exists_frame_ge': ('exact', STD),
    'TwoRowOrder.Release.least_le': ('exact', STD),
    'TwoRowOrder.Release.least_le_average': ('exact', STD),
    'TwoRowOrder.Release.mem_parseval_iff': ('exact', STD),
    'TwoRowOrder.Release.minor_eq': ('exact', STD),
    'TwoRowOrder.Release.sum_minors_through': ('exact', STD),
    'TwoRowOrder.Release.tetraFrame_spec': ('exact', STD),
    'TwoRowOrder.Work.M_bounds_of_cap': ('exact', STD),
    'TwoRowOrder.Work.least_le_of_cap': ('exact', STD),
})
# Version 1.9.0: FrameDeletion. Every name printed by their AxiomAudit.lean files:
# the released theorems, the controls and the hypothesis checks. No sorry anywhere they print.
EXPECT.update({
    'FrameDeletion.Controls.constant_sharp': ('exact', STD),
    'FrameDeletion.Controls.inv_share_ge_needs_minors': ('exact', STD),
    'FrameDeletion.Controls.inv_share_ge_of_le_needs_minors': ('exact', STD),
    'FrameDeletion.Controls.inv_share_ge_three_needs_minors': ('exact', STD),
    'FrameDeletion.Controls.least_le_least_delete_needs_columns': ('exact', STD),
    'FrameDeletion.Controls.least_row': ('exact', STD),
    'FrameDeletion.Controls.minorSq_row': ('exact', STD),
    'FrameDeletion.Controls.oneEntry_delete_least': ('exact', STD),
    'FrameDeletion.Controls.oneEntry_least': ('exact', STD),
    'FrameDeletion.Controls.oneEntry_minor': ('exact', STD),
    'FrameDeletion.Controls.oneEntry_minors': ('exact', STD),
    'FrameDeletion.Controls.oneEntry_share': ('exact', STD),
    'FrameDeletion.Controls.onesRow_apply': ('exact', STD),
    'FrameDeletion.Controls.onesRow_delete_share': ('exact', STD),
    'FrameDeletion.Controls.onesRow_equality': ('exact', STD),
    'FrameDeletion.Controls.onesRow_exists_equality': ('exact', STD),
    'FrameDeletion.Controls.onesRow_minors': ('exact', STD),
    'FrameDeletion.Controls.onesRow_rule_equality': ('exact', STD),
    'FrameDeletion.Controls.onesRow_share': ('exact', STD),
    'FrameDeletion.Controls.repeated_delete_minors': ('exact', STD),
    'FrameDeletion.Controls.repeated_share': ('exact', STD),
    'FrameDeletion.Controls.share_le_of_le_needs_columns': ('exact', STD),
    'FrameDeletion.Controls.share_pos_needs_columns': ('exact', STD),
    'FrameDeletion.Controls.share_pos_needs_minors': ('exact', STD),
    'FrameDeletion.Controls.total_row': ('exact', STD),
    'FrameDeletion.Controls.zeroRow_delete_one': ('exact', STD),
    'FrameDeletion.Controls.zeroRow_delete_two': ('exact', STD),
    'FrameDeletion.Controls.zeroRow_delete_zero': ('exact', STD),
    'FrameDeletion.Controls.zeroRow_left': ('exact', STD),
    'FrameDeletion.Controls.zeroRow_share': ('exact', STD),
    'FrameDeletion.Hypotheses.exists_delete_share_ge_all': ('exact', STD),
    'FrameDeletion.Hypotheses.inv_share_ge_all': ('exact', STD),
    'FrameDeletion.Hypotheses.inv_share_ge_of_le_all': ('exact', STD),
    'FrameDeletion.Hypotheses.inv_share_ge_three_all': ('exact', STD),
    'FrameDeletion.Hypotheses.least_eq_zero_of_lt': ('exact', STD),
    'FrameDeletion.Hypotheses.least_le_least_delete_of_ne': ('exact', STD),
    'FrameDeletion.Hypotheses.least_nonneg': ('exact', STD),
    'FrameDeletion.Hypotheses.share_eq_zero': ('exact', STD),
    'FrameDeletion.Hypotheses.share_le_of_le_all': ('exact', STD),
    'FrameDeletion.Hypotheses.share_nonneg': ('exact', STD),
    'FrameDeletion.Release.exists_delete_share_ge': ('exact', STD),
    'FrameDeletion.Release.inv_share_ge': ('exact', STD),
    'FrameDeletion.Release.inv_share_ge_of_le': ('exact', STD),
    'FrameDeletion.Release.inv_share_ge_three': ('exact', STD),
    'FrameDeletion.Release.least_le_least_delete': ('exact', STD),
    'FrameDeletion.Release.share_le_of_le': ('exact', STD),
    'FrameDeletion.Release.share_pos': ('exact', STD),
    'FrameDeletion.Release.sum_total_delete': ('exact', STD),
})
# Version 1.10.0: DeficitIdentity, RelationAMGM. Every name printed by their AxiomAudit.lean files:
# the released theorems, the controls and the hypothesis checks. No sorry anywhere they print.
EXPECT.update({
    'DeficitIdentity.Controls.G_le_of_lam_nonneg_without_hlam': ('exact', STD),
    'DeficitIdentity.Controls.deficit_identity_without_hw': ('exact', STD),
    'DeficitIdentity.Controls.least_share_le_satisfiable': ('exact', STD),
    'DeficitIdentity.Controls.least_share_le_satisfiable_rel': ('exact', STD),
    'DeficitIdentity.Controls.least_share_le_without_htie': ('exact', STD),
    'DeficitIdentity.Hypotheses.B_eq_kl_without_hF': ('exact', STD),
    'DeficitIdentity.Hypotheses.B_eq_kl_without_hrF': ('exact', STD),
    'DeficitIdentity.Hypotheses.B_eq_kl_without_hrx': ('exact', STD),
    'DeficitIdentity.Hypotheses.B_eq_kl_without_hx': ('exact', STD),
    'DeficitIdentity.Hypotheses.B_nonneg_no_hx': ('exact', STD),
    'DeficitIdentity.Hypotheses.B_nonneg_without_hF': ('exact', STD),
    'DeficitIdentity.Hypotheses.B_nonneg_without_hrF': ('exact', STD),
    'DeficitIdentity.Hypotheses.G_le_of_lam_nonneg_without_hF': ('exact', STD),
    'DeficitIdentity.Hypotheses.G_le_of_lam_nonneg_without_hbal': ('exact', STD),
    'DeficitIdentity.Hypotheses.G_le_of_lam_nonneg_without_hrF': ('exact', STD),
    'DeficitIdentity.Hypotheses.G_le_of_lam_nonneg_without_hrx': ('exact', STD),
    'DeficitIdentity.Hypotheses.G_le_of_lam_nonneg_without_hw': ('exact', STD),
    'DeficitIdentity.Hypotheses.G_le_of_lam_nonneg_without_hx': ('exact', STD),
    'DeficitIdentity.Hypotheses.K_eq_kl_without_hF': ('exact', STD),
    'DeficitIdentity.Hypotheses.K_eq_kl_without_hx': ('exact', STD),
    'DeficitIdentity.Hypotheses.K_nonneg_no_hF_hx': ('exact', STD),
    'DeficitIdentity.Hypotheses.deficit_identity_no_hrF': ('exact', STD),
    'DeficitIdentity.Hypotheses.deficit_identity_without_hF': ('exact', STD),
    'DeficitIdentity.Hypotheses.deficit_identity_without_hbal': ('exact', STD),
    'DeficitIdentity.Hypotheses.deficit_identity_without_hrx': ('exact', STD),
    'DeficitIdentity.Hypotheses.deficit_identity_without_hx': ('exact', STD),
    'DeficitIdentity.Hypotheses.least_share_le_without_hF': ('exact', STD),
    'DeficitIdentity.Hypotheses.least_share_le_without_hbal': ('exact', STD),
    'DeficitIdentity.Hypotheses.least_share_le_without_hlam': ('exact', STD),
    'DeficitIdentity.Hypotheses.least_share_le_without_hrF': ('exact', STD),
    'DeficitIdentity.Hypotheses.least_share_le_without_hrx': ('exact', STD),
    'DeficitIdentity.Hypotheses.least_share_le_without_hw': ('exact', STD),
    'DeficitIdentity.Hypotheses.least_share_le_without_hw0': ('exact', STD),
    'DeficitIdentity.Hypotheses.least_share_le_without_hx': ('exact', STD),
    'DeficitIdentity.Hypotheses.relation_step_no_hrF': ('exact', STD),
    'DeficitIdentity.Hypotheses.relation_step_without_hF': ('exact', STD),
    'DeficitIdentity.Hypotheses.relation_step_without_hrx': ('exact', STD),
    'DeficitIdentity.Hypotheses.relation_step_without_hx': ('exact', STD),
    'DeficitIdentity.Hypotheses.size_step_without_hF': ('exact', STD),
    'DeficitIdentity.Hypotheses.size_step_without_hx': ('exact', STD),
    'DeficitIdentity.Release.B_eq_kl': ('exact', STD),
    'DeficitIdentity.Release.B_nonneg': ('exact', STD),
    'DeficitIdentity.Release.G_le_of_lam_nonneg': ('exact', STD),
    'DeficitIdentity.Release.K_eq_kl': ('exact', STD),
    'DeficitIdentity.Release.K_nonneg': ('exact', STD),
    'DeficitIdentity.Release.deficit_identity': ('exact', STD),
    'DeficitIdentity.Release.least_share_le': ('exact', STD),
    'DeficitIdentity.Release.relation_step': ('exact', STD),
    'DeficitIdentity.Release.size_step': ('exact', STD),
    'RelationAMGM.Proof.amgm_log': ('exact', STD),
    'RelationAMGM.Proof.certified_ineq': ('exact', STD),
    'RelationAMGM.Proof.exists_pos_weight': ('exact', STD),
    'RelationAMGM.Proof.log_ineq': ('exact', STD),
    'RelationAMGM.Proof.log_mono': ('exact', STD),
    'RelationAMGM.Proof.mono_pos': ('exact', STD),
    'RelationAMGM.Proof.relation_ineq': ('exact', STD),
    'RelationAMGM.Proof.share_ineq': ('exact', STD),
    'RelationAMGM.Proof.sharp_value': ('exact', STD),
    'RelationAMGM.Proof.size_ineq': ('exact', STD),
    'RelationAMGM.Proof.sum_alpha_mul': ('exact', STD),
    'RelationAMGM.Release.certified_bound': ('exact', STD),
    'RelationAMGM.Release.log_bound': ('exact', STD),
    'RelationAMGM.Release.relation_step': ('exact', STD),
    'RelationAMGM.Release.share_bound': ('exact', STD),
    'RelationAMGM.Release.sharp_example': ('exact', STD),
    'RelationAMGM.Release.size_step': ('exact', STD),
    'RelationAMGMControls.alpha_no_relation': ('exact', STD),
    'RelationAMGMControls.alpha_one': ('exact', STD),
    'RelationAMGMControls.alpha_three': ('exact', STD),
    'RelationAMGMControls.alpha_two': ('exact', STD),
    'RelationAMGMControls.const_one': ('exact', STD),
    'RelationAMGMControls.const_sqrt_two': ('exact', STD),
    'RelationAMGMControls.const_third': ('exact', STD),
    'RelationAMGMControls.halpha_needed': ('exact', STD),
    'RelationAMGMControls.hcw_needed': ('exact', STD),
    'RelationAMGMControls.hrel_direction_needed': ('exact', STD),
    'RelationAMGMControls.hsum_needed': ('exact', STD),
    'RelationAMGMControls.logC_three': ('exact', STD),
    'RelationAMGMControls.satisfiable': ('exact', STD),
    'RelationAMGMControls.satisfiable_active': ('exact', STD),
    'RelationAMGMControls.three_lt': ('exact', STD),
    'RelationAMGMHypotheses.certified_bound_nonneg': ('exact', STD),
    'RelationAMGMHypotheses.certified_bound_weaker': ('exact', STD),
    'RelationAMGMHypotheses.log_bound_needs_hx': ('exact', STD),
    'RelationAMGMHypotheses.log_bound_weaker': ('exact', STD),
    'RelationAMGMHypotheses.needs_hH': ('exact', STD),
    'RelationAMGMHypotheses.needs_hc': ('exact', STD),
    'RelationAMGMHypotheses.needs_hlam': ('exact', STD),
    'RelationAMGMHypotheses.needs_hm': ('exact', STD),
    'RelationAMGMHypotheses.needs_hmx': ('exact', STD),
    'RelationAMGMHypotheses.needs_htheta': ('exact', STD),
    'RelationAMGMHypotheses.needs_htheta1': ('exact', STD),
    'RelationAMGMHypotheses.needs_hw': ('exact', STD),
    'RelationAMGMHypotheses.needs_hw1': ('exact', STD),
    'RelationAMGMHypotheses.relation_step_needs_hx': ('exact', STD),
    'RelationAMGMHypotheses.relation_step_weaker': ('exact', STD),
    'RelationAMGMHypotheses.share_bound_nonneg': ('exact', STD),
    'RelationAMGMHypotheses.share_bound_weaker': ('exact', STD),
    'RelationAMGMHypotheses.size_step_needs_hx': ('exact', STD),
})


def main(path):
    text = open(path, encoding='utf-8', errors='replace').read()
    got = {}
    for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text):
        got.setdefault(m.group(1), []).append(
            {a.strip() for a in (m.group(2) or '').replace('\n', ' ').split(',') if a.strip()})
    bad = 0
    if re.search(r'ofReduceBool|trustCompiler', text):
        print('AUDIT FAIL: ofReduceBool / trustCompiler printed')
        bad = 1
    for name, (kind, want) in EXPECT.items():
        for s in got.get(name, [None]):
            if s is None:
                ok = False
            elif kind == 'exact':
                ok = s == want
            else:
                ok = want in s
            print('%-48s %-6s %-50s %s' % (name, kind, sorted(s) if s is not None else 'NOT PRINTED',
                                            'OK' if ok else 'FAIL'))
            bad |= not ok
    for name in sorted(set(got) - set(EXPECT)):
        print('AUDIT FAIL: unexpected print %s %s' % (name, got[name]))
        bad = 1
    print('AUDIT', 'FAIL' if bad else 'OK')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
