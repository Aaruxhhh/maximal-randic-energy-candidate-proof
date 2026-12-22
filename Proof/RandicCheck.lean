import RandicGramTests
import RandicCorollaries
import RandicAnalyticExtended
import RandicTarget
import RandicComplete
import RandicReduction
import RandicCommon
import RandicBridge
import RandicTests
import RandicDeterminant
import RandicForest
import RandicComplex

-- Check the original proposition and its proof independently of the reports below.
example : Randic.MaximalRandic := Randic.maximal_randic
#check Randic.MaximalRandic
#check Randic.maximal_randic
#print axioms RandicAnalytic.sqrt2_bounds
#print axioms RandicAnalytic.delta_bounds
#print axioms RandicAnalytic.double_sun_phi_strict_anti
#print axioms RandicAnalytic.balanced_double_sun_pos
#print axioms RandicAnalytic.common_neighbor_gain_ge
#print axioms RandicAnalytic.cubicG_pos_of_endpoints
#print axioms RandicAnalytic.cubic_table_row1
#print axioms RandicAnalytic.cubic_table_row2
#print axioms RandicAnalytic.cubic_table_row3
#print axioms RandicAnalytic.cubic_k_ge_3
#print axioms RandicAnalytic.direct_leaf_sqrt_id
#print axioms RandicAnalytic.direct_leaf_large
#print axioms RandicAnalytic.direct_leaf_u1_pair
#print axioms RandicAnalytic.one_vertex_core_u1
#print axioms RandicAnalytic.branch_k_ge_4_excluded
#print axioms RandicAnalytic.core_size_lt_ten_no_branch
#print axioms RandicAnalytic.core_size_lt_ten_one_branch
#print axioms RandicAnalytic.even_convex_monotone_nonneg
#print axioms RandicAnalytic.benchmark_balance
#print axioms RandicAnalytic.rational_similarity_edges
#print axioms RandicRefExtended.double_sun_balanced_unique_prod
#print axioms RandicRefExtended.double_sun_balance_strictly_better
#print axioms RandicRefExtended.direct_leaf_line2_monotone_d
#print axioms RandicRefExtended.direct_leaf_u_ge_3_all
#print axioms RandicRefExtended.direct_leaf_u2_u1_all
#print axioms RandicRefExtended.one_vertex_core_u1_all_ge_6
#print axioms RandicRefExtended.rational_similarity_edges_all
#print axioms RandicRefExtended.schur_arm_2x2_and_local_W
#print axioms RandicRefExtended.hermitian_ip_light_real_part
#print axioms RandicRefExtended.domination_sign_flips
#print axioms RandicRefExtended.compression_order_and_parity
#print axioms RandicRefExtended.handshaking_le_s
#print axioms RandicRefExtended.section6_constants
#print axioms RandicRefExtended.descartes_gap_le
#print axioms Randic.root_lower
#print axioms Randic.tpos
#print axioms Randic.base_lower
#print axioms Randic.outer_lower
#print axioms Randic.linear_lower
#print axioms Randic.threshold_lower
#print axioms Randic.enclosed_bound
#print axioms Randic.passed_limit
#print axioms Randic.divide_covers
#print axioms Randic.head_rank
#print axioms Randic.locate
#print axioms Randic.numerical_limit
#print axioms Randic.scaled_mass
#print axioms Randic.matrix_limit
#print axioms Randic.all_boxes_limit
#print axioms Randic.certificate_checked
#print axioms Randic.starting_boxes_covered
#print axioms Randic.shared
#print axioms Randic.two_classes
#print axioms Randic.two_representatives
#print axioms Randic.common_components
#print axioms Randic.two_step_degree
#print axioms Randic.no_branch_degree
#print axioms Randic.branch_degree
#print axioms Randic.at_most_one_cycle
#print axioms Randic.det_shift
#print axioms Randic.det_integrand_eq
#print axioms Randic.determinant_integral
#print axioms Randic.graph_integral
#print axioms Randic.primitive_deriv
#print axioms Randic.kernel_integrable
#print axioms Randic.kernel_integral
#print axioms Randic.log_term_top
#print axioms Randic.log_term_small
#print axioms Randic.scalar_integral
#print axioms Randic.delta_small
#print axioms Randic.core_count_bound
#print axioms Randic.max_core_degree
#print axioms Randic.covered_of_pass
#print axioms Randic.covered_of_divide
#print axioms Randic.replay_covers
#print axioms Randic.hermitianR
#print axioms Randic.diagonal_bound
#print axioms Randic.rotated_bound
#print axioms Randic.orbit_bound
#print axioms Randic.sign_contraction
#print axioms Randic.mask_symm
#print axioms Randic.contracts
#print axioms Randic.sun_order
#print axioms Randic.double_order
#print axioms Randic.balanced_exists
#print axioms Randic.rejects_corruptions
#print axioms Randic.checked_profile
#print axioms Randic.gram_log_bound
#print axioms Randic.projected_diag
#print axioms Randic.forest_log_gain
#print axioms Randic.complex_shift
#print axioms Randic.shift_nonzero
#print axioms Randic.complex_integral


#print axioms Randic.Global.Site.bare_bound
#print axioms Randic.Global.Site.charge_bound
#print axioms Randic.Global.graph_deficit
#print axioms Randic.Global.spanning_deficit
#print axioms Randic.Pendant.actual_bill
#print axioms Randic.Gram.checked
#print axioms Randic.Gram.all_envelopes
#print axioms Randic.Gram.all_contractions
#print axioms Randic.Grow.classified
#print axioms Randic.Pendant.one
#print axioms Randic.Pendant.many
#print axioms Randic.resolve_connected
#print axioms Randic.maximal_randic
#print axioms RandicStatementAudit.odd
#print axioms RandicStatementAudit.even
#print axioms RandicStatementAudit.sun_ok
#print axioms RandicStatementAudit.pair_ok
#print axioms RandicStatementAudit.triangle_tie
#print axioms RandicStatementAudit.orders
#print axioms Randic.Gram.rejects_corruptions
#print axioms Randic.odd_eq_iff
#print axioms Randic.even_eq_iff
#print axioms Randic.tree_of_sun_iso
#print axioms Randic.tree_of_double_iso
#print axioms Randic.sun_tree
#print axioms Randic.double_tree
#print axioms Randic.tree_extremal
#print axioms Randic.maximizer_is_tree
