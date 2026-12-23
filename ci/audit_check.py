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
# Frames37: the (7,3) frame attains 1/49, so M_C(3,7) >= 1/49 (the upper bound is open). No sorry anywhere.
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
