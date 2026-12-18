import SharpPSD
import Lean.Util.CollectAxioms

/-! Audit every declaration defined by the project, including private and generated
declarations. The allowed list is the standard Lean axiom set. -/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let projectNames := env.constants.fold (init := #[]) fun names name _ =>
    match env.getModuleIdxFor? name with
    | some idx =>
      if env.allImportedModuleNames[idx.toNat]?.any (fun mod => (`SharpPSD).isPrefixOf mod) then
        names.push name
      else
        names
    | none => names
  if projectNames.isEmpty then
    throwError "No SharpPSD declarations found in the imported environment."
  let standard := #[`propext, `Classical.choice, `Quot.sound]
  let mut theoremCount : Nat := 0
  for name in projectNames do
    let axs ← collectAxioms name
    if axs.any (fun ax => !standard.contains ax) then
      logError m!"{name} depends on unexpected axioms {axs}"
    if let some (.thmInfo _) := env.find? name then
      theoremCount := theoremCount + 1
  logInfo m!"Audited {projectNames.size} SharpPSD declarations, including {theoremCount} theorems."

#print axioms SharpPSD.opt_attained
#print axioms SharpPSD.sdp_attained
#print axioms SharpPSD.opt_le_sdp
#print axioms SharpPSD.sphereCurve_feasible
#print axioms SharpPSD.geodesic_objective_derivatives
#print axioms SharpPSD.hessianAction_form
#print axioms SharpPSD.local_maximum_secondOrder
#print axioms SharpPSD.centerRows_trace
#print axioms SharpPSD.normalizedGram_feasible
#print axioms SharpPSD.projector_trace_identity
#print axioms SharpPSD.certificate_test
#print axioms SharpPSD.matrix_certificate
#print axioms SharpPSD.curvature_bound
#print axioms SharpPSD.upper_certificate
#print axioms SharpPSD.noisy_certificate
#print axioms SharpPSD.certificate_equality
#print axioms SharpPSD.strict_local_bound
#print axioms SharpPSD.lower_dual
#print axioms SharpPSD.symmetric_range
#print axioms SharpPSD.symmetric_strict
#print axioms SharpPSD.scalar_shift_bound
#print axioms SharpPSD.cost_rank_dual_slack
#print axioms SharpPSD.cost_rank_threshold
#print axioms SharpPSD.cost_rank_positive_direction
#print axioms SharpPSD.cost_rank_binary_gap
#print axioms SharpPSD.cost_rank_binary_gap_equality
#print axioms SharpPSD.automatic_stationarity
#print axioms SharpPSD.cost_rank_curvature_only
#print axioms SharpPSD.width_two_nonstationary
#print axioms SharpPSD.weightedCost_apply
#print axioms SharpPSD.weightedProjector_range
#print axioms SharpPSD.weightedMean_range
#print axioms SharpPSD.weighted_dual_psd
#print axioms SharpPSD.weighted_dual_kernel
#print axioms SharpPSD.weightedCost_psd
#print axioms SharpPSD.weightedCost_rank
#print axioms SharpPSD.weightedCost_stationary
#print axioms SharpPSD.weightedCost_multiplier
#print axioms SharpPSD.weightedCost_value
#print axioms SharpPSD.weightedCost_optima
#print axioms SharpPSD.weighted_decomposition
#print axioms SharpPSD.weighted_orthogonal
#print axioms SharpPSD.weighted_hessian_split
#print axioms SharpPSD.critical_cost_overlap
#print axioms SharpPSD.quadraticSpan_iff_projectorSpan
#print axioms SharpPSD.simplexFrame_data
#print axioms SharpPSD.simplexFrame_antipodal
#print axioms SharpPSD.simplex_projectorSpan
#print axioms SharpPSD.antipodal_span_bound
#print axioms SharpPSD.frame_strict_of_span
#print axioms SharpPSD.frame_nonglobal_factor
#print axioms SharpPSD.simplexFrame_strict
#print axioms SharpPSD.frame_curvature_at
#print axioms SharpPSD.hessian_eigenvalue_le
#print axioms SharpPSD.span_dimension_bound
#print axioms SharpPSD.critical_saddle
#print axioms SharpPSD.frame_lower_sdp
#print axioms SharpPSD.range_sharp
#print axioms SharpPSD.frame_strict_requires_span
#print axioms SharpPSD.no_larger_multiplicative_constant
#print axioms SharpPSD.no_smaller_additive_constant
#print axioms SharpPSD.local_infimum
#print axioms SharpPSD.strict_rank_infimum
#print axioms SharpPSD.small_strict_infimum
#print axioms SharpPSD.simplex_ratios
#print axioms SharpPSD.equality_classification
#print axioms SharpPSD.weighted_critical
#print axioms SharpPSD.allOnes_rank
#print axioms SharpPSD.exists_circle_angles
#print axioms SharpPSD.circle_rounding_mean
#print axioms SharpPSD.width_two_scan_bound
#print axioms SharpPSD.polygon_moments
#print axioms SharpPSD.polygon_cut_norm
#print axioms SharpPSD.polygon_cut_value
#print axioms SharpPSD.polygon_cut_ratio
#print axioms SharpPSD.polygon_ratio_tendsto
#print axioms SharpPSD.width_two_scan_sharp
#print axioms SharpPSD.Spherical.scan_eq_best
#print axioms SharpPSD.Spherical.boundary_in_scan
#print axioms SharpPSD.Spherical.circle_chain
#print axioms SharpPSD.Spherical.mu_two
#print axioms SharpPSD.Spherical.width_two_infimum
#print axioms SharpPSD.Spherical.angular_abs
#print axioms SharpPSD.Spherical.angular_second
#print axioms SharpPSD.Spherical.angular_cross
#print axioms SharpPSD.Spherical.best_attained
#print axioms SharpPSD.general_rounding_bound
#print axioms SharpPSD.Spherical.uniform_design
#print axioms SharpPSD.Spherical.best_upper
#print axioms SharpPSD.Spherical.strict_rounding_witness
#print axioms SharpPSD.Spherical.curvature_rounding_witness
#print axioms SharpPSD.Spherical.general_infimum
#print axioms SharpPSD.transfer_eq
#print axioms SharpPSD.transfer_cross
#print axioms SharpPSD.transfer_action
#print axioms SharpPSD.transfer_norm
#print axioms SharpPSD.transfer_identity
#print axioms SharpPSD.transfer_fourth
#print axioms SharpPSD.phi_kernel
#print axioms SharpPSD.phi_orthogonal_constant
#print axioms SharpPSD.complement_iff
#print axioms SharpPSD.hessian_constant_mode
#print axioms SharpPSD.hessian_rotation_mode
#print axioms SharpPSD.hessian_zero_moment_mode
#print axioms SharpPSD.incidence_vertex
#print axioms SharpPSD.edgeOuter_gram
#print axioms SharpPSD.simplex_fourth_identity
#print axioms SharpPSD.simplex_fourth_charpoly
#print axioms SharpPSD.explicit_moment_frame
#print axioms SharpPSD.fourth_quadratic_sum
#print axioms SharpPSD.fourth_quadratic_positive
#print axioms SharpPSD.fourth_projectorSpan
#print axioms SharpPSD.spherical_fourth_charpoly
#print axioms SharpPSD.hessian_polynomial_identity
#print axioms SharpPSD.simplex_hessian_charpoly
#print axioms SharpPSD.fourth_hessian_charpoly
#print axioms SharpPSD.rayleigh_counterexample
#print axioms SharpPSD.least_eigenvalue_bound
#print axioms SharpPSD.range_coefficients
