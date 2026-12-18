# Sharp PSD Landscape V4 · Lean 4 Formal Verification

[Original manuscript](paper/sharp_psd_landscape_v4.tex) · [Item-by-item correspondence table](VERIFICATION.md) · [Lean entry point](SharpPSD.lean) · [Full verification log](VERIFY.log) · [File checksums](SHA256SUMS)

## Verification summary

This project covers the 12 numbered mathematical results of V4, the associated definitions and unnumbered corollaries, and the Hessian characteristic polynomials and multiplicities of the two frameworks in Appendix A. It builds on general proofs from the older `SDP/formalization` workspace, supplemented and re-checked against the current TeX version. The source package can be used as a standalone Lake project.

| Check | Result |
|---|---|
| Build from source after extraction | Lean 4.36.0, 46 proof modules plus 1 aggregate entry point |
| Transitive axiom audit | Audits **1,474** distinct project declarations, including **1,277** theorem-type declarations; the only allowed dependencies are `propext`, `Classical.choice`, `Quot.sound` |
| Kernel replay | All 47 modules pass individually. Automatically generated auxiliary theorems are counted in the module entries; after deduplication by name, the count matches the axiom audit |
| Key conclusions | [Audit.lean](Audit.lean) lists the axiom dependencies of 119 declarations separately. The proof sources contain no `sorry`, `admit`, or newly added axioms |

Declaration counts here include auxiliary theorems generated automatically by Lean. For the number of results in the paper, see the [item-by-item correspondence table](VERIFICATION.md). The SHA-256 of the original manuscript is `E9E0D1DAD78207015BAD6B7EF8B9255ACE21D81DE6F1B8488AE8B1D339A3D225`.

## How to re-verify

After installing Git and elan, run the following commands in the extracted project directory. The first run requires network access to fetch the pinned toolchain, Mathlib, and the dependency cache. The package contains no build artifacts or dependency repositories.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

On Windows with PowerShell 7, you can also run `./Verify.ps1 -FetchCache -Replay`. If a matching local Mathlib repository and build cache are already available, the commands used for this verification are as follows. Replace the example path with a path on your machine.

```powershell
./Verify.ps1 -MathlibCheckout 'C:/path/to/mathlib4-4.36.0' -Replay
```

[Verify.ps1](Verify.ps1) compares the commit of every dependency in [lake-manifest.json](lake-manifest.json) and checks whether tracked files have been modified. Local override configuration is written only to `.lake/`. Mathlib is pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This re-verification started from an empty project build directory and reused precompiled external dependencies.

[Replay.lean](Replay.lean) uses `Lean.Kernel.Environment.replay` shipped with Lean 4.36. Starting from an environment containing only external dependencies, it replays the constants of project modules one by one in import order, including private ones. The script also checks that every name has entered the kernel environment and rejects new axioms as well as unsafe or partial constants in the project. This avoids the abnormal exit that occurs when `leanchecker --verbose SharpPSD` loads the whole package in parallel on Windows. The audit and replay cover this project only; the Lean and Mathlib dependencies use the pinned versions.

## How to read and reuse

Use `import SharpPSD` in this project to import all results. You can inspect the following declarations in a new Lean file.

```lean
import SharpPSD
#check SharpPSD.curvature_bound
#check SharpPSD.strict_local_bound
#check SharpPSD.equality_classification
#check SharpPSD.Spherical.general_infimum
#check SharpPSD.simplex_hessian_charpoly
#print axioms SharpPSD.fourth_hessian_charpoly
```

- Rows and columns are represented by arbitrary finite types, corresponding to n and k, respectively. Real matrices with the usual Frobenius pairing are used. `slack` is defined as D−Q, and `hessianForm` already includes the coefficient −2.
- `ConcaveAt` requires an upper bound on the full Hessian quadratic form for every tangent vector. Equality at the largest eigenvalue is represented jointly by a bound over the entire tangent space and a nonzero eigenvector attaining equality. `StrictLocalMaxModulo` excludes points with equal value outside the right orthogonal orbit in a relative neighborhood of the feasible set.
- For `Spherical.general_infimum` and `width_two_infimum`, the parameter `useSDP = true` uses SDP as the denominator, while `false` uses the binary optimum OPT as the denominator. `valid` requires all projections to be nonzero. Width-two boundary cuts are treated as one-sided limits.


# Correspondence Between the Original Manuscript and Lean Declarations

The reference is [sharp_psd_landscape_v4.tex](paper/sharp_psd_landscape_v4.tex) in the package. Numbering follows the shared theorem counter of the original manuscript. Manuscript line numbers refer to the unmodified TeX file. Click a declaration name to view its source. The omitted namespace prefix is `SharpPSD.`. Also see the [index of 119 axiom outputs](Audit.lean).

## The 12 Numbered Results in the Main Text

| Location | Main Lean declarations | Machine-checked content |
|---|---|---|
| Theorem 2.1 · L235 · `thm:bound` | [`matrix_certificate`](SharpPSD/MatrixBound.lean#L51) [`curvature_bound`](SharpPSD/Curvature.lean#L214) [`no_larger_multiplicative_constant`](SharpPSD/Sharpness.lean#L263) [`no_smaller_additive_constant`](SharpPSD/Sharpness.lean#L279) | Uses only feasibility, PSD, and the tangential curvature upper bound. Separately rules out a larger multiplicative coefficient and, with that coefficient fixed, a smaller additive loss. |
| Corollary 2.2 · L269 · `cor:cert` | [`upper_certificate`](SharpPSD/Curvature.lean#L224) [`noisy_certificate`](SharpPSD/MatrixBound.lean#L90) | The binary value, the SDP value, and a computable upper bound. Allows a certified curvature upper bound with an absolute error. |
| Theorem 2.3 · L291 · `thm:strict` | [`strict_local_bound`](SharpPSD/Nonattainment.lean#L133) | Every feasible local maximizer with an arbitrary nonzero PSD cost strictly exceeds the bound. No additional rank or spanning assumptions on the cost are made. |
| Corollary 2.4 · L343 · `cor:symmetric` | [`symmetric_range`](SharpPSD/Symmetric.lean#L52) [`symmetric_strict`](SharpPSD/Symmetric.lean#L64) | The SDP interval loss for arbitrary real symmetric costs, and strictness when the interval length is positive. |
| Theorem 3.1 · L382 · `thm:rank` | [`cost_rank_dual_slack`](SharpPSD/CostRank.lean#L209) [`cost_rank_threshold`](SharpPSD/CostRank.lean#L216) [`cost_rank_positive_direction`](SharpPSD/CostRank.lean#L223) | When the cost rank is at most k, a second-order critical point solves the SDP. A non-optimal stationary point admits a strictly positive curvature direction. |
| Corollary 3.2 · L404 · `cor:binary` | [`cost_rank_binary_gap`](SharpPSD/RankGap.lean#L223) [`cost_rank_binary_gap_equality`](SharpPSD/RankClassification.lean#L438) | When the cost rank is k+1, the gap between the SDP value and the binary value is at most OPT/k. Critical instances attain equality. |
| Proposition 3.3 · L425 · `prop:auto` | [`automatic_stationarity`](SharpPSD/Auto.lean#L136) [`cost_rank_curvature_only`](SharpPSD/Auto.lean#L161) [`width_two_nonstationary`](SharpPSD/Auto.lean#L168) | For k≥3, symmetric costs suffice. The all-ones cost counterexample for k=2 has zero Hessian, nonzero gradient, and objective value 2<4. |
| Lemma 4.1 · L474 · `lem:decomp` | [`weighted_decomposition`](SharpPSD/WeightedDecomposition.lean#L114) [`weighted_orthogonal`](SharpPSD/WeightedDecomposition.lean#L92) [`weighted_hessian_split`](SharpPSD/WeightedDecomposition.lean#L185) | For arbitrary positive weights: the unique decomposition of tangent vectors, weighted orthogonality, and the two square terms. The left-hand side keeps the usual Frobenius metric. |
| Theorem 4.2 · L508 · `thm:sharp` | [`simplexFrame_data`](SharpPSD/WeightedSimplex.lean#L237) [`frame_strict_of_span`](SharpPSD/WeightedStrict.lean#L89) [`frame_nonglobal_factor`](SharpPSD/LocalMaximum.lean#L335) [`critical_saddle`](SharpPSD/Saddle.lean#L76) [`frame_curvature_at`](SharpPSD/WeightedStrict.lean#L132) | Directed simplex edges give k(k+1) rows. General frames satisfying the moment and spanning conditions verify, respectively, strict non-global maximality, degenerate saddle points, and the exact upper spectral endpoint and equality for every τ≥0. |
| Proposition 4.3 · L583 · `prop:class` | [`equality_classification`](SharpPSD/RankClassification.lean#L421) [`weighted_critical`](SharpPSD/WeightedDecomposition.lean#L232) [`allOnes_rank`](SharpPSD/FrameValues.lean#L37) | The forward direction supplies active rows, signs, multipliers, three sets of moment identities, and a cost equality. For every optimal solution, the principal submatrix on the retained indices is the same rank-one matrix. The converse constructs a critical equality from any positive-weight frame satisfying the conditions. |
| Theorem 5.1 · L630 · `thm:round` | [`Spherical.circle_chain`](SharpPSD/GeneralRoundInfima.lean#L139) [`Spherical.scan_eq_best`](SharpPSD/GeneralRoundInfima.lean#L128) [`Spherical.width_two_infimum`](SharpPSD/GeneralRoundInfima.lean#L54) [`width_two_scan_sharp`](SharpPSD/PolygonCuts.lean#L328) | A two-sided inequality, the optimal value of the open-interval scan, the infimum 4/π² under both denominators, and a strict local maximizer example. |
| Proposition 5.2 · L678 · `prop:round` | [`general_rounding_bound`](SharpPSD/GeneralRound.lean#L378) [`Spherical.general_infimum`](SharpPSD/GeneralRoundInfima.lean#L25) [`Spherical.strict_rounding_witness`](SharpPSD/GeneralRoundSharp.lean#L405) [`Spherical.curvature_rounding_witness`](SharpPSD/GeneralRoundSharp.lean#L447) | For every k≥2, the infimum under both denominators is (k−1)μₖ². Also proves that for each fixed τ, the normalization-by-n lower-bound error can be made arbitrarily small. |

## Definitions, Unnumbered Results, and Proof Details

| Location in manuscript | Corresponding declarations |
|---|---|
| §1 Binary objective, elliptope, and factorization | [`binaryValue`](SharpPSD/Model.lean#L54) [`opt`](SharpPSD/Model.lean#L56) [`elliptope`](SharpPSD/Model.lean#L42) [`sdp`](SharpPSD/Model.lean#L50) [`objective`](SharpPSD/Model.lean#L48) [`Feasible`](SharpPSD/Model.lean#L38) [`opt_attained`](SharpPSD/Model.lean#L177) [`sdp_attained`](SharpPSD/Model.lean#L154) [`opt_le_sdp`](SharpPSD/Model.lean#L170) |
| §2 Tangent space and second derivatives along row-wise great circles | [`Tangent`](SharpPSD/Model.lean#L40) [`gradient`](SharpPSD/Geodesic.lean#L138) [`hessianForm`](SharpPSD/Model.lean#L68) [`hessianAction`](SharpPSD/Tangent.lean#L147) [`geodesic_objective_derivatives`](SharpPSD/Geodesic.lean#L143) [`hessianAction_form`](SharpPSD/Tangent.lean#L150) [`local_maximum_secondOrder`](SharpPSD/Geodesic.lean#L232) |
| §2 Curvature and the largest eigenvalue | [`ConcaveAt`](SharpPSD/Model.lean#L71) [`SecondOrder`](SharpPSD/Model.lean#L74) [`hessian_eigenvalue_le`](SharpPSD/Appendix.lean#L80) [`frame_max_curvature`](SharpPSD/Sharpness.lean#L132) [`rayleigh_counterexample`](SharpPSD/Consequences.lean#L44) |
| §2 Projections, the Schur product, and equality | [`centerRows_trace`](SharpPSD/MatrixBound.lean#L19) [`normalizedGram_feasible`](SharpPSD/MatrixBound.lean#L26) [`projector_trace_identity`](SharpPSD/MatrixBound.lean#L37) [`certificate_test`](SharpPSD/Certificate.lean#L35) [`certificate_equality`](SharpPSD/Certificate.lean#L121) [`certificate_sign`](SharpPSD/Certificate.lean#L130) |
| §2 Fourth-order terms for local strictness | [`moment4_linear`](SharpPSD/Noise.lean#L38) [`noise_moments`](SharpPSD/Noise.lean#L120) [`symRad_exact`](SharpPSD/Quartic.lean#L34) [`mean_gain`](SharpPSD/Quartic.lean#L63) [`local_gain_nonpos`](SharpPSD/Nonattainment.lean#L108) |
| §2 Diagonal shifts and dual attainment | [`upper_dual`](SharpPSD/Symmetric.lean#L15) [`lower_dual`](SharpPSD/Symmetric.lean#L45) [`slack_sub_diagonal`](SharpPSD/Curvature.lean#L255) [`objective_sub_diagonal`](SharpPSD/Curvature.lean#L268) [`sdp_sub_diagonal`](SharpPSD/Curvature.lean#L274) [`scalar_shift_bound`](SharpPSD/MatrixBound.lean#L99) [`least_eigenvalue_bound`](SharpPSD/Consequences.lean#L16) |
| §3 Degenerate rows and the remaining rank-one directions | [`multiplier_ge_diag`](SharpPSD/CostRank.lean#L66) [`zero_cost_row`](SharpPSD/CostRank.lean#L85) [`rank_gap_matrix`](SharpPSD/RankGap.lean#L165) [`zero_curvature_kernel`](SharpPSD/Auto.lean#L33) |
| §4.1 Weighted moments, projections, and values | [`WeightedMoments`](SharpPSD/Weighted.lean#L20) [`weightedCost_apply`](SharpPSD/Weighted.lean#L37) [`weightedMean_range`](SharpPSD/WeightedKernel.lean#L25) [`weightedProjector_range`](SharpPSD/WeightedKernel.lean#L36) [`weighted_dual_psd`](SharpPSD/WeightedKernel.lean#L46) [`weighted_dual_kernel`](SharpPSD/WeightedKernel.lean#L57) [`weightedCost_rank`](SharpPSD/Weighted.lean#L164) [`weightedCost_psd`](SharpPSD/Weighted.lean#L156) [`weightedCost_value`](SharpPSD/Weighted.lean#L88) [`weightedCost_optima`](SharpPSD/Weighted.lean#L271) |
| §4.1 Algebraic relation between the critical cost and the existing projection example | [`critical_cost_overlap`](SharpPSD/FrameValues.lean#L340) |
| §4.2 Spanning, necessity, and minimality of antipodal frames | [`quadraticSpan_iff_projectorSpan`](SharpPSD/WeightedSpanEq.lean#L83) [`frame_strict_requires_span`](SharpPSD/WeightedSpan.lean#L112) [`simplexFrame_antipodal`](SharpPSD/WeightedSimplex.lean#L113) [`simplex_projectorSpan`](SharpPSD/WeightedSpanEq.lean#L199) [`antipodal_span_bound`](SharpPSD/WeightedSpanEq.lean#L204) [`span_dimension_bound`](SharpPSD/Saddle.lean#L57) |
| §4.2 The strict example with exactly k(k+1) rows and the infimum | [`simplexFrame_strict`](SharpPSD/WeightedSimplex.lean#L244) [`simplex_ratios`](SharpPSD/LocalInfima.lean#L57) [`local_infimum`](SharpPSD/LocalInfima.lean#L101) [`strict_rank_infimum`](SharpPSD/LocalInfima.lean#L107) [`small_strict_infimum`](SharpPSD/LocalInfima.lean#L113) |
| §4.2 Sharpness of the symmetric-cost bound | [`frame_lower_sdp`](SharpPSD/WeightedStrict.lean#L166) [`range_sharp`](SharpPSD/Saddle.lean#L104) [`range_coefficients`](SharpPSD/Consequences.lean#L64) |
| §4.3 Deleting zero rows and simultaneous sign changes | [`Active`](SharpPSD/RankClassification.lean#L23) [`signedCost`](SharpPSD/RankClassification.lean#L28) [`signedFactor`](SharpPSD/RankClassification.lean#L25) |
| §5 The width-two scan, one-sided limits, and regular polygons | [`exists_circle_angles`](SharpPSD/CircleRounding.lean#L113) [`circle_rounding_mean`](SharpPSD/CircleRounding.lean#L253) [`Spherical.boundary_in_scan`](SharpPSD/GeneralRoundInfima.lean#L197) [`polygon_moments`](SharpPSD/PolygonMoments.lean#L173) [`polygon_cut_norm`](SharpPSD/PolygonCuts.lean#L212) [`polygon_cut_value`](SharpPSD/PolygonCuts.lean#L274) [`polygon_cut_ratio`](SharpPSD/PolygonCuts.lean#L281) [`polygon_ratio_tendsto`](SharpPSD/PolygonCuts.lean#L291) |
| §5 Spherical means and higher-dimensional examples | [`sphereMu`](SharpPSD/GeneralRound.lean#L20) [`Spherical.angular_abs`](SharpPSD/GeneralRoundInfima.lean#L248) [`Spherical.angular_second`](SharpPSD/GeneralRoundInfima.lean#L263) [`Spherical.angular_cross`](SharpPSD/GeneralRoundInfima.lean#L271) [`Spherical.best_attained`](SharpPSD/GeneralRound.lean#L282) [`Spherical.uniform_design`](SharpPSD/GeneralRoundSharp.lean#L236) [`Spherical.best_upper`](SharpPSD/GeneralRoundSharp.lean#L314) |
| §6 Discussion | Restates the preceding results; locate them by the corresponding numbering. |

## Spectrum of Appendix A

| Content | Corresponding declarations |
|---|---|
| Coordinate definitions, actions, and norms of T and Φ | [`fourthOperator`](SharpPSD/FourthOperator.lean#L16) [`symmetricMode`](SharpPSD/Spectrum.lean#L20) [`transfer_eq`](SharpPSD/Transfer.lean#L24) [`transfer_cross`](SharpPSD/Transfer.lean#L43) [`transfer_norm`](SharpPSD/Transfer.lean#L55) [`transfer_action`](SharpPSD/Transfer.lean#L168) [`transfer_identity`](SharpPSD/Appendix.lean#L49) [`phi_kernel`](SharpPSD/PhiKernel.lean#L46) |
| Constant tangent fields, rotations, and the orthogonal complement | [`phi_orthogonal_constant`](SharpPSD/Appendix.lean#L40) [`complement_iff`](SharpPSD/Appendix.lean#L18) [`hessian_constant_mode`](SharpPSD/Spectrum.lean#L131) [`hessian_rotation_mode`](SharpPSD/Spectrum.lean#L154) [`hessian_zero_moment_mode`](SharpPSD/Spectrum.lean#L190) |
| Incidence matrices of simplex edges and the spectrum of T | [`edgeOuter_gram`](SharpPSD/RankSimplex.lean#L48) [`incidence_vertex`](SharpPSD/RankIncidence.lean#L85) [`simplex_fourth_identity`](SharpPSD/RankSimplex.lean#L97) [`simplex_fourth_charpoly`](SharpPSD/RankSimplex.lean#L115) |
| Multiplicities and fourth moments of the coordinate axes and the cube | [`explicit_moment_frame`](SharpPSD/MomentFrame.lean#L314) [`transfer_fourth`](SharpPSD/Appendix.lean#L62) [`fourth_quadratic_sum`](SharpPSD/WeightedSpanEq.lean#L155) [`fourth_quadratic_positive`](SharpPSD/WeightedSpanEq.lean#L180) [`fourth_projectorSpan`](SharpPSD/WeightedSpanEq.lean#L195) [`spherical_fourth_charpoly`](SharpPSD/RankFourth.lean#L172) |
| Full spectrum and multiplicities of the tangent-space Hessian | [`tangentHessian`](SharpPSD/Transfer.lean#L63) [`hessian_polynomial_identity`](SharpPSD/Transfer.lean#L218) [`spectrumTable`](SharpPSD/FullSpectrum.lean#L20) [`simplex_hessian_charpoly`](SharpPSD/FullSpectrum.lean#L59) [`fourth_hessian_charpoly`](SharpPSD/FullSpectrum.lean#L73) |

Characteristic polynomials are represented as polynomials with real coefficients; the exponent of `X - C λ` gives the algebraic multiplicity of the eigenvalue λ. The common factor corresponds to constant tangent fields, rotations, and the orthogonal complement, and the two frameworks each append their remaining factors. Equal roots are merged automatically, and when a multiplicity is zero the corresponding factor equals 1. The linear order on the coordinates only serves to avoid enumerating unordered pairs more than once; one may take `κ = Fin k`.


