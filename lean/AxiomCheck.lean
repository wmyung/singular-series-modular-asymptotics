import SingularSeries

/-!
# Axiom Audit for `SingularSeries`

Run via `lake env lean AxiomCheck.lean`.
Every theorem below must depend ONLY on standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound`) — NEVER `sorryAx` or custom axioms.
-/

-- HigherDFT.lean (Proposition 2.9(1)–(3) for ALL m ≥ 1 and ALL odd primes p ≥ 3, plus p = 2)
#print axioms SingularSeries.fLocal_marginal_projection
#print axioms SingularSeries.fLocal_marginal_projection_two
#print axioms SingularSeries.fLocal_endpoint_average
#print axioms SingularSeries.fLocal_mD_dft

-- LocalFactors.lean (Theorem 2.1(1)–(2) including p = 2, and Theorem 2.1(3) E_joint / W_joint mirror antisymmetry)
#print axioms SingularSeries.f3Local_at_two
#print axioms SingularSeries.f3Local_eq_S2Local_of_zero
#print axioms SingularSeries.f3Local_eq_ramanujan_of_ne_zero
#print axioms SingularSeries.f3Local_eq_dirichlet_chars
#print axioms SingularSeries.f3Local_2d_ramanujan
#print axioms SingularSeries.f3Local_2d_dft
#print axioms SingularSeries.interiorCoprimeCount_mirror_add
#print axioms SingularSeries.W_primorial_mirror_antisymmetry
#print axioms SingularSeries.EJoint_mirror_add
#print axioms SingularSeries.WJoint_mirror_antisymmetry

-- AnalyticLemmas.lean (Lemma 4.2(2), eq. (6.4), Lemma 6.1, Euler/Bernoulli/combinatorial identities)
#print axioms SingularSeries.truncated_harmonic_bound
#print axioms SingularSeries.sum_inv_sq_tail_le
#print axioms SingularSeries.sum_min_sq_le
#print axioms SingularSeries.mv_freq_inequality
#print axioms SingularSeries.montgomery_vaughan_inequality
#print axioms SingularSeries.linear_cancellation_all_m
#print axioms SingularSeries.choose_two_add_eq
#print axioms SingularSeries.partition_block_half_bound
#print axioms SingularSeries.bernoulli_local_dvd
#print axioms SingularSeries.bernoulli_local_ndvd
#print axioms SingularSeries.prop28_euler_factor_two
#print axioms SingularSeries.prop28_euler_factor_odd
#print axioms SingularSeries.prop28_dilation_euler_factor
#print axioms SingularSeries.divisor_euler_factor_dvd
#print axioms SingularSeries.divisor_euler_factor_ndvd

-- SymmetryAndCert.lean (Corollary 2.5(1),(3), Corollary 2.6, Proposition 2.7)
#print axioms SingularSeries.oddSum_neg
#print axioms SingularSeries.oddSum_zero
#print axioms SingularSeries.martingale_consistency
#print axioms SingularSeries.A7_legendre_factor_at_3_eq_zero
#print axioms SingularSeries.complex_exp_sub_one_norm_le
#print axioms SingularSeries.real_exp_neg_lower_taylor
#print axioms SingularSeries.parseval_orthogonality_abstract
#print axioms SingularSeries.certified_mod10_rank_inversion
#print axioms SingularSeries.certified_mod14_rank_inversion
#print axioms SingularSeries.certified_mod30_positive_half_ranking

-- Theorem23Assembly.lean (Theorem 2.3(2)–(3) conditional assembly for m ≥ 2)
#print axioms SingularSeries.theorem23_part3_pointwise_identity
#print axioms SingularSeries.theorem23_part3_limit_coeff
#print axioms SingularSeries.theorem23_part3_average_assembly
#print axioms SingularSeries.cumulant_binomial_remainder

-- FourPointDFT.lean (All-order Dirichlet expansion, 6-case 3D DFT, Universal Factorization, Marginals, Pi_4 Mobius, 3D Inclusion-Exclusion)
#print axioms SingularSeries.fLocal_eq_dirichlet_chars
#print axioms SingularSeries.fLocal_avg_nonzero_eq_SLocalTilde
#print axioms SingularSeries.g4Local_3d_ramanujan
#print axioms SingularSeries.g4Local_eq_inv_3d_dft
#print axioms SingularSeries.g4Local_3d_dft
#print axioms SingularSeries.g4Local_dft_endpoint_zero
#print axioms SingularSeries.g4Local_dft_planar_ab
#print axioms SingularSeries.g4Local_dft_planar_bc
#print axioms SingularSeries.g4Local_dft_axis_0b0
#print axioms SingularSeries.g4Local_dft_additive_plane
#print axioms SingularSeries.g4Local_universal_factorization
#print axioms SingularSeries.g4Local_universal_factorization_ne
#print axioms SingularSeries.g4Local_twisted_sum_v
#print axioms SingularSeries.g4Local_twisted_sum_u
#print axioms SingularSeries.g4Local_twisted_double_sum_zero
#print axioms SingularSeries.f3Hat_shifted_char_expansion
#print axioms SingularSeries.g4Local_marginal_x3
#print axioms SingularSeries.g4Local_marginal_x1
#print axioms SingularSeries.g4Local_marginal_x2
#print axioms SingularSeries.g4Local_mobius_pi4
#print axioms SingularSeries.inclusion_exclusion_kernel_identity

-- Unboundedness.lean (Sine-wave probability measure, odd/even character expectation, B_1 variance, Euler collapse, martingale max, AM-GM shifted tail)
#print axioms SingularSeries.sineMeasure_nonneg
#print axioms SingularSeries.sineMeasure_sum_eq_one
#print axioms SingularSeries.sineMeasure_expect_char_even
#print axioms SingularSeries.sineMeasure_expect_char_odd
#print axioms SingularSeries.bernoulli_B1_sum_sq
#print axioms SingularSeries.unboundedness_euler_factor_collapse
#print axioms SingularSeries.unboundedness_two_factor_cancel
#print axioms SingularSeries.martingale_max_mono
#print axioms SingularSeries.am_gm_reciprocal_shifted_bound

-- FrontierBounds.lean (Theorem 2.10(2b) band-limited dilated Fejer measure & Euler factors; Theorem 2.11 exact 2D Kloosterman reciprocity; Theorems 2.12-2.13 Raabe, boundary collapse, & Bonferroni sieve)
#print axioms SingularSeries.fejer_weight_sum
#print axioms SingularSeries.unboundedness_Q_euler_factor
#print axioms SingularSeries.fejer_local_totient_factor
#print axioms SingularSeries.fejer_dilated_measure_nonneg
#print axioms SingularSeries.fejer_dilated_measure_sum_eq_one
#print axioms SingularSeries.shifted_divisor_reciprocity_identity
#print axioms SingularSeries.raabe_psi_tilde_sum
#print axioms SingularSeries.div_reciprocity_dvd_collapse
#print axioms SingularSeries.boundary_euler_collapse_p
#print axioms SingularSeries.cm5_quadratic_ratio
#print axioms SingularSeries.bonferroni_even_odd_bounds
#print axioms SingularSeries.freq_counting_product_identity
#print axioms SingularSeries.freq_counting_local_bound
#print axioms SingularSeries.mixed_conductor_coprime_zero
#print axioms SingularSeries.diagonal_tau_euler_factor
#print axioms SingularSeries.external_prime_transfer_factor
#print axioms SingularSeries.multiblock_riemann_sum_identity
#print axioms SingularSeries.lattice_det_multiple_of_modulus
#print axioms SingularSeries.lattice_slope_injective
#print axioms SingularSeries.prime_reciprocal_coeff_unique
#print axioms SingularSeries.corner_exponent_10_over_9_arith
#print axioms SingularSeries.single_prime_diag_divisor_identity
#print axioms SingularSeries.composite_conductor_euler_identities
#print axioms SingularSeries.singular_series_pair_and_conv_identities
#print axioms SingularSeries.wheel_odd_abel_coeff_identity

-- WallAFinite.lean (Bilinear Kloosterman Lemma 9.3 finite moment & autocorrelation inequalities)
#print axioms SingularSeries.WallAFinite.weighted_power
#print axioms SingularSeries.WallAFinite.double_holder
#print axioms SingularSeries.WallAFinite.autocorrelation_le_zero
#print axioms SingularSeries.WallAFinite.energy_moment
#print axioms SingularSeries.WallAFinite.bilinear_from_moments

-- WallABoundaries.lean (Section 9 dyadic box partitions, window spacing, cell classification, and cofactor uniqueness)
#print axioms SingularSeries.WallABoundaries.unique_box
#print axioms SingularSeries.WallABoundaries.term1_and_swapped_term2
#print axioms SingularSeries.WallABoundaries.small_box_endpoint
#print axioms SingularSeries.WallABoundaries.old_term_small_corner_overlap
#print axioms SingularSeries.WallABoundaries.old_prime_supported_overlap
#print axioms SingularSeries.WallABoundaries.ordered_distinct_count
#print axioms SingularSeries.WallABoundaries.normalized_boundary_mass
#print axioms SingularSeries.WallABoundaries.unique_cofactor
#print axioms SingularSeries.WallABoundaries.cofactor_unmarked
#print axioms SingularSeries.WallABoundaries.window_exponents
#print axioms SingularSeries.WallABoundaries.window_gap
#print axioms SingularSeries.WallABoundaries.unique_cell
#print axioms SingularSeries.WallABoundaries.boundary_shell

-- A3Moment.lean (Theorem 2.11(3) Phase 2 cutoff, weighted Cauchy-Schwarz, and annealed divisor-mixture moments)
#print axioms SingularSeries.A3Moment.cutoff
#print axioms SingularSeries.A3Moment.weighted_cauchy
#print axioms SingularSeries.A3Moment.annealed_moment

-- PrimorialNoise.lean (Theorem 2.10(5) Phase 3 CRT Bernoulli thinning, polynomial linear extraction, and shell exponents)
#print axioms SingularSeries.PrimorialNoise.required_coordinates_survive
#print axioms SingularSeries.PrimorialNoise.full_mask_survival
#print axioms SingularSeries.PrimorialNoise.first_noise_coefficient
#print axioms SingularSeries.PrimorialNoise.summed_shell_exponents

-- WallC.lean (Theorem 7.8 Phase 4 endpoint centering, triangular pair defect, discrete second difference, shell E_2, normalized variance, and middle-coordinate local majorants)
#print axioms SingularSeries.WallC.endpoint_centering
#print axioms SingularSeries.WallC.partialSum_succ
#print axioms SingularSeries.WallC.pairDefect_succ
#print axioms SingularSeries.WallC.pairDefect_triangular
#print axioms SingularSeries.WallC.pairDefect_square_secondDifference
#print axioms SingularSeries.WallC.shell_E2
#print axioms SingularSeries.WallC.normalized_variance
#print axioms SingularSeries.WallC.middleMass_nondividing
#print axioms SingularSeries.WallC.middleMass_dividing

-- ChannelGap.lean (Theorem 7.8 Phase 4 CRT progression spread/error, pole normalization, isotropic log coefficient 6+c_2, slanted quotients, constant drift vanishing, and fibre box loss)
#print axioms SingularSeries.WallCChannels.geometric_spread
#print axioms SingularSeries.WallCChannels.progression_deviation
#print axioms SingularSeries.WallCChannels.crt_error
#print axioms SingularSeries.WallCChannels.pole_normalization
#print axioms SingularSeries.WallCChannels.isotropic_log_coefficient
#print axioms SingularSeries.WallCChannels.quotient_left_active
#print axioms SingularSeries.WallCChannels.quotient_right_active
#print axioms SingularSeries.WallCChannels.constant_drift_cancels
#print axioms SingularSeries.WallCChannels.quotient_volume
#print axioms SingularSeries.WallCChannels.fibre_box_loss

-- V190Bounds.lean (v1.9.0 Wall B effective transfer-inverse / upper 5/3 bounds & Wall A 35/9 outer-density cancellation)
#print axioms SingularSeries.V190Bounds.transfer_inverse_norm_bound
#print axioms SingularSeries.V190Bounds.transfer_mertens_factor_ratio
#print axioms SingularSeries.V190Bounds.transfer_eigenvalue_match
#print axioms SingularSeries.V190Bounds.upper_conductor_local_sum
#print axioms SingularSeries.V190Bounds.upper_concavity_bracket_neg
#print axioms SingularSeries.V190Bounds.outer_density_local_cancellation
#print axioms SingularSeries.V190Bounds.corner_exponent_35_over_9_arith

-- V200Bounds.lean (v2.0.0 Wall B effective 3/2 upper bound, Wall A all-even 8/9 restoration & higher-order log coeff, Wall C ordinary endpoint & G(w_0) nonvanishing)
#print axioms SingularSeries.V200Bounds.wallB_3over2_f_local_factor
#print axioms SingularSeries.V200Bounds.wallB_universal_collapse_lambdaB
#print axioms SingularSeries.V200Bounds.wallB_phi_half_concavity_neg
#print axioms SingularSeries.V200Bounds.wallB_lemma41_exponent_arith
#print axioms SingularSeries.V200Bounds.wallA_all_even_8_over_9_arith
#print axioms SingularSeries.V200Bounds.wallA_local_3_difference_factors
#print axioms SingularSeries.V200Bounds.wallA_local_restoration_identities
#print axioms SingularSeries.V200Bounds.higher_order_log_coeff_identity
#print axioms SingularSeries.V200Bounds.wallC_mellin_residue_shift
#print axioms SingularSeries.V200Bounds.wallC_no_prime_zero_in_G

-- V210Bounds.lean (v2.1.0 K_q structural suite & H(q) lower bound, Wall C cutoffs/tail/diagonal cancellation, Wall A Endpoint Smoothing Law, Wall B r=2 / fixed even r K4 resolution & transfer-adapted cotangent transport)
#print axioms SingularSeries.V210Bounds.wallA_corner_synergy_arith
#print axioms SingularSeries.V210Bounds.wallA_Hq_lower_local_euler
#print axioms SingularSeries.V210Bounds.wallA_primorial_two_factor
#print axioms SingularSeries.V210Bounds.wallC_single_prime_increment_identity
#print axioms SingularSeries.V210Bounds.wallC_local_prime_params
#print axioms SingularSeries.V210Bounds.wallC_row_inversion_local
#print axioms SingularSeries.V210Bounds.wallC_phi_inv_convolution_local
#print axioms SingularSeries.V210Bounds.wallC_odd_cotangent_euler_match
#print axioms SingularSeries.V210Bounds.wallC_leading_cutoff_coeffs
#print axioms SingularSeries.V210Bounds.wallC_diagonal_smooth_cancel_local
#print axioms SingularSeries.V210Bounds.wallA_smooth_euler_collapse_p
#print axioms SingularSeries.V210Bounds.wallA_smooth_exponent_balance
#print axioms SingularSeries.V210Bounds.wallB_k4_main_term_local_collapse
#print axioms SingularSeries.V210Bounds.wallB_k4_j0_restoration_factor
#print axioms SingularSeries.V210Bounds.wallB_k4_g1_totient_bound
#print axioms SingularSeries.V210Bounds.wallB_k4_p7_inverse_bound
#print axioms SingularSeries.V210Bounds.wallB_k4_exponent_balance
#print axioms SingularSeries.V210Bounds.wallB_transfer_cotangent_collapse

-- AnalyticFoundations.lean (v2.3.0 Abel summation, Weyl-van der Corput A-process, Kuzmin-Landau, van der Corput q=2, R3 discrete curvature)
#print axioms SingularSeries.abel_summation_complex
#print axioms SingularSeries.abel_summation_backward_diff
#print axioms SingularSeries.weyl_differencing_shift_sum
#print axioms SingularSeries.weyl_differencing_sq_sum
#print axioms SingularSeries.weyl_van_der_corput_ineq
#print axioms SingularSeries.weyl_van_der_corput_unit_bound
#print axioms SingularSeries.inv_one_sub_ePhase_eq
#print axioms SingularSeries.norm_inv_one_sub_ePhase
#print axioms SingularSeries.one_add_cos_div_sin_le
#print axioms SingularSeries.kuzmin_landau_bound_monotone
#print axioms SingularSeries.kuzmin_landau_bound_antitone
#print axioms SingularSeries.kuzmin_landau_inv_bound_monotone
#print axioms SingularSeries.kuzmin_landau_inv_bound_antitone
#print axioms SingularSeries.vdc_second_deriv_bound_monotone
#print axioms SingularSeries.vdc_second_deriv_bound_antitone
#print axioms SingularSeries.R3_discrete_second_difference
#print axioms SingularSeries.triple_shell_B_expansion
