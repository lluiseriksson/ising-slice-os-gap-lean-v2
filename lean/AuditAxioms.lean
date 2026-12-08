import IsingSliceOSGap

/-!
# AuditAxioms: Kernel Axiom Oracle for IsingSliceOSGap (ARR-2026-1PEAQQ7JWA8X19W4 v2)

Prints the exact Lean 4.36.0 kernel axiom footprint for all 30 exported theorems.
Expected: only subsets of `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms.
-/

#print axioms IsingSliceOSGap.finSum_cauchy_schwarz
#print axioms IsingSliceOSGap.abs_dot_le_of_norm_bounds
#print axioms IsingSliceOSGap.pythagoras_orth_decomp
#print axioms IsingSliceOSGap.siteForm_qEmbed
#print axioms IsingSliceOSGap.transferOp_unique_and_selfAdjoint
#print axioms IsingSliceOSGap.transferOp_qEmbed
#print axioms IsingSliceOSGap.transferOp_iterate_qEmbed
#print axioms IsingSliceOSGap.symKernel_pow_eq_smul_tiltKernel_pow
#print axioms IsingSliceOSGap.gibbsPathSum_eq_inner_pow
#print axioms IsingSliceOSGap.gibbsPartition_eq_inner_pow
#print axioms IsingSliceOSGap.bulkGibbs_exact_identity
#print axioms IsingSliceOSGap.bondForm_beta_neg_obstruction_L1
#print axioms IsingSliceOSGap.projected_pow_intertwine
#print axioms IsingSliceOSGap.projected_pow_normSq_le
#print axioms IsingSliceOSGap.mixed_connCorr_bound
#print axioms IsingSliceOSGap.six_term_connected_bound
#print axioms IsingSliceOSGap.gibbs_six_term_connected_uniform
#print axioms IsingSliceOSGap.cone_propagation
#print axioms IsingSliceOSGap.inner_pow_floor_diag
#print axioms IsingSliceOSGap.inner_pow_floor_offdiag
#print axioms IsingSliceOSGap.normalised_gibbs_clustering
#print axioms IsingSliceOSGap.inner_ratio_approx
#print axioms IsingSliceOSGap.groundKernel_stochastic_and_reversible
#print axioms IsingSliceOSGap.groundKernel_intertwining
#print axioms IsingSliceOSGap.norm_dressVac_sq_le
#print axioms IsingSliceOSGap.ground_state_clustering_and_susceptibility
#print axioms IsingSliceOSGap.bulk_gibbs_stationary_limit_bound
#print axioms IsingSliceOSGap.dobrushin_single_site_osc_bound
#print axioms IsingSliceOSGap.dobrushin_sharp_rate_le_alpha
#print axioms IsingSliceOSGap.nonvacuity_interacting_rational_witness
