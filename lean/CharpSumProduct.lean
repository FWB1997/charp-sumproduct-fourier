module

public import CharpSumProduct.DirectSumFiber
public import CharpSumProduct.HasseSchmidtCocycle
public import CharpSumProduct.TruncPolyRing
public import CharpSumProduct.FiniteRingHarmonic
public import CharpSumProduct.SupercriticalParseval
public import CharpSumProduct.Kneser
public import CharpSumProduct.Mann
public import CharpSumProduct.SubHalfEngine
public import CharpSumProduct.SubHalfConcrete
public import CharpSumProduct.SubHalfStep1Measure
public import CharpSumProduct.SubHalfTreeBridge
public import CharpSumProduct.DrinfeldAndTreePruning
public import CharpSumProduct.SubHalfUnconditional
public import CharpSumProduct.TadicNormalityAE

/-!
# Positive-Characteristic Discretized Sum-Product, $L^2$-Flattening, and Nonlinear Fourier Decay

Root module for the Lean 4.36.0 formalization accompanying
*Discretized Sum-Product Beyond the Parseval Threshold, Positive-Characteristic $L^2$-Flattening,
and Nonlinear Fourier Decay over $\mathbb{F}_q((t))$*.

All 14 submodules compile cleanly under the Lean 4.36 module system with `autoImplicit = false`,
`relaxedAutoImplicit = false`, zero `sorry`s, zero warnings, and zero custom axioms. Below we
execute `#print axioms` across all flagship exported theorems to certify that every single result
depends strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

-- 1. DirectSumFiber.lean: Constant-1 direct-sum fiber & zero-divisor density preservation
#print axioms CharpSumProduct.direct_sum_fiber_card_bound
#print axioms CharpSumProduct.mul_image_density_preserved
#print axioms CharpSumProduct.direct_sum_mul_fiber_card_bound
#print axioms CharpSumProduct.direct_sum_mul_fiber_card_bound_submodule
#print axioms CharpSumProduct.direct_sum_mul_fiber_finrank_bound
#print axioms CharpSumProduct.submodularity_mul_diff_finrank
#print axioms CharpSumProduct.finite_field_bilinear_span_exceeds
#print axioms CharpSumProduct.finite_field_bilinear_basis_witness

-- 2. HasseSchmidtCocycle.lean: Characteristic-free Hasse-Schmidt derivatives & char-2 Frobenius cocycle
#print axioms CharpSumProduct.hasseDeriv_mul
#print axioms CharpSumProduct.hasseDeriv_one_subst
#print axioms CharpSumProduct.hasseDeriv_two_subst
#print axioms CharpSumProduct.hasseDeriv_three_subst
#print axioms CharpSumProduct.char2_hasseDeriv_three_subst
#print axioms CharpSumProduct.char2_frobenius_cocycle_comp
#print axioms CharpSumProduct.char2_hasseDeriv_one_ratio_eq_zero
#print axioms CharpSumProduct.char2_log_ratio_hasse_deriv
#print axioms CharpSumProduct.char2_additive_series_hasseDeriv_three_eq_zero
#print axioms CharpSumProduct.char2_additive_series_frobeniusNonlinearity_eq_zero
#print axioms CharpSumProduct.ultrametric_char2_frobenius_similitude
#print axioms CharpSumProduct.ultrametric_char2_frobenius_similitude_of_uniform_bound

-- 3. FiniteRingHarmonic.lean: General finite-ring DFT, zero-loss Frostman, constant-1 multilinear CS
#print axioms CharpSumProduct.FiniteRingHarmonic.parseval_finite_ring
#print axioms CharpSumProduct.FiniteRingHarmonic.dft_addConv
#print axioms CharpSumProduct.FiniteRingHarmonic.dft_mulPush
#print axioms CharpSumProduct.FiniteRingHarmonic.addConv_preserves_coset_bound
#print axioms CharpSumProduct.FiniteRingHarmonic.unitMulPush_preserves_ideal_bound
#print axioms CharpSumProduct.FiniteRingHarmonic.asymStep_preserves_ideal_bound
#print axioms CharpSumProduct.FiniteRingHarmonic.iterAsymStep_preserves_ideal_bound
#print axioms CharpSumProduct.FiniteRingHarmonic.biMultiExpSum_step_left_const1
#print axioms CharpSumProduct.FiniteRingHarmonic.multilinear_cauchy_schwarz_step
#print axioms CharpSumProduct.FiniteRingHarmonic.iterated_cauchy_schwarz_const1
#print axioms CharpSumProduct.FiniteRingHarmonic.iterated_bidirectional_cauchy_schwarz_const1
#print axioms CharpSumProduct.FiniteRingHarmonic.terminal_bilinear_plancherel_bound
#print axioms CharpSumProduct.FiniteRingHarmonic.multilinear_expSum_bound_from_flattening
#print axioms CharpSumProduct.FiniteRingHarmonic.multilinear_expSum_power_decay
#print axioms CharpSumProduct.FiniteRingHarmonic.multilinear_expSum_power_decay_from_gain
#print axioms CharpSumProduct.FiniteRingHarmonic.biMultiExpSum_power_decay
#print axioms CharpSumProduct.FiniteRingHarmonic.truncPoly_residueChar_nondegenerate
#print axioms CharpSumProduct.FiniteRingHarmonic.parseval_truncPoly

-- 4. TruncPolyRing.lean: Concrete F[[t]]/(t^m), filtration slices, tree branching & untwisted sharpness
#print axioms CharpSumProduct.TruncPoly.card_truncPoly
#print axioms CharpSumProduct.TruncPoly.finrank_truncPoly
#print axioms CharpSumProduct.finrank_filtSub_step
#print axioms CharpSumProduct.finrank_eq_sum_slice_finrank
#print axioms CharpSumProduct.finrank_proj_eq_sum_slice_finrank
#print axioms CharpSumProduct.sliceSub_mul_le
#print axioms CharpSumProduct.slice_mul_growth_lower_bound
#print axioms CharpSumProduct.slice_mul_growth_lower_bound_fin
#print axioms CharpSumProduct.tree_branching_card_bound
#print axioms CharpSumProduct.sharpModule_mul_invariant
#print axioms CharpSumProduct.sharpModule_unit_mul_eq
#print axioms CharpSumProduct.sharpSubring_add_sharpModule_finrank

-- 5. SupercriticalParseval.lean: Unconditional Theorem 1.1 & General Twisted Subring Proposition 1.2
#print axioms CharpSumProduct.residueChar_nondegenerate
#print axioms CharpSumProduct.parseval_truncPoly_ring
#print axioms CharpSumProduct.ringDFT_mulShift_eq_pushProj
#print axioms CharpSumProduct.supercritical_high_freq_energy_bound
#print axioms CharpSumProduct.parseval_asymmetric_l2_flattening_supercritical
#print axioms CharpSumProduct.asymStep_l2_flattening_supercritical
#print axioms CharpSumProduct.one_mem_twistedSubring
#print axioms CharpSumProduct.mul_mem_twistedSubring
#print axioms CharpSumProduct.twistedSharpModule_mul_invariant
#print axioms CharpSumProduct.twistedSharpModule_unit_mul_eq
#print axioms CharpSumProduct.twistedSubring_finrank
#print axioms CharpSumProduct.twistedSharpModule_finrank
#print axioms CharpSumProduct.twistedSubring_add_twistedSharpModule_finrank
#print axioms CharpSumProduct.twistedSharpModule_uniform_zero_flattening

-- 6. Kneser.lean: Unconditional Kneser's Addition Theorem (1955) via DeVos (2013)
#print axioms CharpSumProduct.Kneser.kneser_addition_theorem
#print axioms CharpSumProduct.Kneser.finiteCyclicKneser_proved

-- 7. Mann.lean: Unconditional Mann's Theorem (1942) on finite scales via Dyson (1945)
#print axioms CharpSumProduct.Mann.dyson_mann_finite_scale
#print axioms CharpSumProduct.Mann.mann_finite_scale_theorem
#print axioms CharpSumProduct.Mann.mann_iterated_density
#print axioms CharpSumProduct.Mann.mann_iterated_covering

-- 8. SubHalfEngine.lean: Sub-half product-of-differences submodularity, unconditional Kneser-Mann & graded slices
#print axioms CharpSumProduct.submodularity_mul_prod_finrank
#print axioms CharpSumProduct.submodularity_mul_list_prod_finrank
#print axioms CharpSumProduct.submodularity_mul_prod_uniform_bound
#print axioms CharpSumProduct.subspacePow_eq_top_of_stable
#print axioms CharpSumProduct.stabilizer_chain_field_generation
#print axioms CharpSumProduct.homogeneous_coset_descent_to_twisted_tree
#print axioms CharpSumProduct.cyclic_full_to_contiguous_interval
#print axioms CharpSumProduct.coarse_block_schnirelmann_density
#print axioms CharpSumProduct.coarse_block_schnirelmann_density_with_error
#print axioms CharpSumProduct.schnirelmann_sumset_density
#print axioms CharpSumProduct.schnirelmann_double_covers_of_half
#print axioms CharpSumProduct.schnirelmann_basis_covering
#print axioms CharpSumProduct.coarse_block_cover_of_schnirelmann
#print axioms CharpSumProduct.coarse_block_cover_of_mann
#print axioms CharpSumProduct.coarse_grained_lift_to_full_interval
#print axioms CharpSumProduct.kneser_iterated_mod_covering
#print axioms CharpSumProduct.kneser_mann_interval_lift
#print axioms CharpSumProduct.sum_slice_growth_basis_ge
#print axioms CharpSumProduct.graded_slice_full_interval_contradiction
#print axioms CharpSumProduct.subhalf_counting_bound
#print axioms CharpSumProduct.graded_slice_basis_contradiction
#print axioms CharpSumProduct.truncPoly_nsmul_char_eq_zero

-- 9. SubHalfConcrete.lean: Concrete TruncPoly F m Theorem 1.5 wiring & end-to-end Steps 1-2-3 assembly
#print axioms CharpSumProduct.finrank_add_mul_inv_eq
#print axioms CharpSumProduct.quotient_set_submodularity
#print axioms CharpSumProduct.quotient_set_submodularity_list_prod
#print axioms CharpSumProduct.isQuotientTwistedTree_unit_mul_iff
#print axioms CharpSumProduct.isQuotientTwistedTree_imp_unitInvariant
#print axioms CharpSumProduct.concrete_truncPoly_ratio_descent_tree
#print axioms CharpSumProduct.concrete_truncPoly_ratio_descent_basis
#print axioms CharpSumProduct.concrete_truncPoly_ratio_descent
#print axioms CharpSumProduct.concrete_quotient_pureProd_dim_bound
#print axioms CharpSumProduct.concrete_quotient_pureProd_dim_bound_of_diff
#print axioms CharpSumProduct.grassmann_unit_rescale_subspace_growth
#print axioms CharpSumProduct.step1_pfr_double_subspace_to_growth
#print axioms CharpSumProduct.step1_pfr_to_quotient_submodularity
#print axioms CharpSumProduct.theorem1_5_subhalf_steps123_assembly

-- 10. TadicNormalityAE.lean: End-to-end measure-theoretic Corollary 1.13 (almost-everywhere t-adic normality)
#print axioms CharpSumProduct.TadicNormalityAE.tadicChar_tShift_iterate
#print axioms CharpSumProduct.TadicNormalityAE.freqNorm_shiftFreq_sub
#print axioms CharpSumProduct.TadicNormalityAE.cylinder_fourier_expansion
#print axioms CharpSumProduct.TadicNormalityAE.cylinder_fourier_l1_norm_eq_one
#print axioms CharpSumProduct.TadicNormalityAE.tadic_weyl_l2_variance_bound
#print axioms CharpSumProduct.TadicNormalityAE.tadic_weyl_ae_tendsto_zero
#print axioms CharpSumProduct.TadicNormalityAE.tadic_normal_all_cylinders_ae

-- 11. SubHalfStep1Measure.lean: Unconditional GGMT PFR, two-set BSG, double CS & Step 1 front-half
#print axioms CharpSumProduct.ggmt_pfr_proved
#print axioms CharpSumProduct.two_set_bsg_card
#print axioms CharpSumProduct.double_cs_extract_Bstar
#print axioms CharpSumProduct.measure_flattening_failure_to_step1_sets

-- 12. SubHalfTreeBridge.lean: Admissible quotient tree bridge, Frostman active-val density & Cor 1.7 bounds
#print axioms CharpSumProduct.finrank_subfield_mul_finrank_eq
#print axioms CharpSumProduct.isAdmissibleTreeParam_iff_finrank_rel
#print axioms CharpSumProduct.isAdmissibleTreeParam_iff_finrank_zmod
#print axioms CharpSumProduct.isAdmissibleTreeParam_iff_finrank_div
#print axioms CharpSumProduct.isQuotientTwistedTree_iff_of_max_activeVal
#print axioms CharpSumProduct.quotientTree_avoidance_imp_addSubgroup_closure_top
#print axioms CharpSumProduct.frostman_sigma_imp_activeVal_density
#print axioms CharpSumProduct.frostman_sigma_imp_M_star_lower_bound
#print axioms CharpSumProduct.quotientTree_proj_card_bound
#print axioms CharpSumProduct.cor1_7a_quotientTree_mass_bound
#print axioms CharpSumProduct.cor1_7a_quotientTree_mass_bound_half
#print axioms CharpSumProduct.regularBranching_quotientTree_proj_card_bound
#print axioms CharpSumProduct.cor1_7b_regularBranching_quotientTree_mass_bound

-- 13. DrinfeldAndTreePruning.lean: Prop 1.2 full Frostman, Drinfeld Ore-Moore contrast & ultrametric tree pruning
#print axioms CharpSumProduct.twistedSharpModule_uniform_frostman
#print axioms CharpSumProduct.twistedSubring_units_uniform_frostman_sharp
#print axioms CharpSumProduct.twistedSubring_units_uniform_frostman
#print axioms CharpSumProduct.oreMoorePoly_isQLinearPoly
#print axioms CharpSumProduct.oreMoorePoly_F_linear
#print axioms CharpSumProduct.oreMoorePoly_additive
#print axioms CharpSumProduct.oreMoorePoly_derivative_const
#print axioms CharpSumProduct.oreMoorePoly_second_derivative_eq_zero
#print axioms CharpSumProduct.oreMoorePoly_char2_hasseDeriv_three_eq_zero
#print axioms CharpSumProduct.addSubgroup_uniform_dft_zero_or_one
#print axioms CharpSumProduct.proper_addSubgroup_has_nonzero_unit_dft_peak
#print axioms CharpSumProduct.tree_pruning_uniform_bound
#print axioms CharpSumProduct.tree_pruning_alternating_node_bound
#print axioms CharpSumProduct.tree_pruning_alternating_bound
#print axioms CharpSumProduct.prime_field_non_trapping_iff_val_diff_gcd_one
#print axioms CharpSumProduct.char2_frobenius_odd_d_tree_pullback

-- 14. SubHalfUnconditional.lean: 100% unconditional Theorems 1.5, Corollaries 1.7(a)-(b) & Theorem 1.8
#print axioms CharpSumProduct.theorem1_5_subhalf_asymmetric_l2_flattening
#print axioms CharpSumProduct.corollary1_7a_unconditional_subhalf_flattening
#print axioms CharpSumProduct.corollary1_7b_regular_branching_subhalf_flattening
#print axioms CharpSumProduct.theorem1_8_subhalf_multilinear_expSum_decay
