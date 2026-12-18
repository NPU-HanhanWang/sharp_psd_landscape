# 原稿与 Lean 声明对照

基准是包内的 [sharp_psd_landscape_v4.tex](paper/sharp_psd_landscape_v4.tex)。编号按原稿共用的 theorem 计数器排列。原稿行号指未改动的 TeX 文件。点击声明名可查看源码。省略的命名空间前缀为 `SharpPSD.`。另附 [119 项公理输出索引](Audit.lean)。

## 正文的 12 项编号结果

| 位置 | 主要 Lean 声明 | 机器检查的内容 |
|---|---|---|
| 定理 2.1 · L235 · `thm:bound` | [`matrix_certificate`](SharpPSD/MatrixBound.lean#L51) [`curvature_bound`](SharpPSD/Curvature.lean#L214) [`no_larger_multiplicative_constant`](SharpPSD/Sharpness.lean#L263) [`no_smaller_additive_constant`](SharpPSD/Sharpness.lean#L279) | 仅用可行性、PSD 和切向曲率上界。分别排除较大的乘法系数，以及固定该系数时较小的加性损失。 |
| 推论 2.2 · L269 · `cor:cert` | [`upper_certificate`](SharpPSD/Curvature.lean#L224) [`noisy_certificate`](SharpPSD/MatrixBound.lean#L90) | 二元值、SDP 值和可计算上界。允许带绝对误差的已认证曲率上界。 |
| 定理 2.3 · L291 · `thm:strict` | [`strict_local_bound`](SharpPSD/Nonattainment.lean#L133) | 任意非零 PSD 成本的可行局部极大点严格超过界。没有附加成本秩或张成假设。 |
| 推论 2.4 · L343 · `cor:symmetric` | [`symmetric_range`](SharpPSD/Symmetric.lean#L52) [`symmetric_strict`](SharpPSD/Symmetric.lean#L64) | 任意实对称成本的 SDP 区间损失，在区间长度为正时的严格性。 |
| 定理 3.1 · L382 · `thm:rank` | [`cost_rank_dual_slack`](SharpPSD/CostRank.lean#L209) [`cost_rank_threshold`](SharpPSD/CostRank.lean#L216) [`cost_rank_positive_direction`](SharpPSD/CostRank.lean#L223) | 成本秩至多 k 时二阶临界点解 SDP。非最优驻点存在严格正曲率方向。 |
| 推论 3.2 · L404 · `cor:binary` | [`cost_rank_binary_gap`](SharpPSD/RankGap.lean#L223) [`cost_rank_binary_gap_equality`](SharpPSD/RankClassification.lean#L438) | 成本秩 k+1 时，SDP 与点值之差至多为 OPT/k。临界实例达到等号。 |
| 命题 3.3 · L425 · `prop:auto` | [`automatic_stationarity`](SharpPSD/Auto.lean#L136) [`cost_rank_curvature_only`](SharpPSD/Auto.lean#L161) [`width_two_nonstationary`](SharpPSD/Auto.lean#L168) | k≥3 时对称成本已足够。k=2 的全一成本反例有零 Hessian、非零梯度和目标值 2<4。 |
| 引理 4.1 · L474 · `lem:decomp` | [`weighted_decomposition`](SharpPSD/WeightedDecomposition.lean#L114) [`weighted_orthogonal`](SharpPSD/WeightedDecomposition.lean#L92) [`weighted_hessian_split`](SharpPSD/WeightedDecomposition.lean#L185) | 任意正权重下切向量的唯一分解、加权正交与两个平方项。左侧保留通常的 Frobenius 度量。 |
| 定理 4.2 · L508 · `thm:sharp` | [`simplexFrame_data`](SharpPSD/WeightedSimplex.lean#L237) [`frame_strict_of_span`](SharpPSD/WeightedStrict.lean#L89) [`frame_nonglobal_factor`](SharpPSD/LocalMaximum.lean#L335) [`critical_saddle`](SharpPSD/Saddle.lean#L76) [`frame_curvature_at`](SharpPSD/WeightedStrict.lean#L132) | 有向单纯形边给出 k(k+1) 行。一般满足矩和张成条件的框架分别验证严格非全局极大、退化鞍点、每个 τ≥0 的精确上谱端点与等号。 |
| 命题 4.3 · L583 · `prop:class` | [`equality_classification`](SharpPSD/RankClassification.lean#L421) [`weighted_critical`](SharpPSD/WeightedDecomposition.lean#L232) [`allOnes_rank`](SharpPSD/FrameValues.lean#L37) | 正向给出活跃行、符号、乘子、三组矩和成本等式。每个最优解在保留指标上的主子矩阵为同一个秩一矩阵。逆向从任意满足条件的正权重框架构造临界等号。 |
| 定理 5.1 · L630 · `thm:round` | [`Spherical.circle_chain`](SharpPSD/GeneralRoundInfima.lean#L139) [`Spherical.scan_eq_best`](SharpPSD/GeneralRoundInfima.lean#L128) [`Spherical.width_two_infimum`](SharpPSD/GeneralRoundInfima.lean#L54) [`width_two_scan_sharp`](SharpPSD/PolygonCuts.lean#L328) | 两重不等式、开区间扫描最优值、两个分母下的下确界 4/π² 和严格局部极大实例。 |
| 命题 5.2 · L678 · `prop:round` | [`general_rounding_bound`](SharpPSD/GeneralRound.lean#L378) [`Spherical.general_infimum`](SharpPSD/GeneralRoundInfima.lean#L25) [`Spherical.strict_rounding_witness`](SharpPSD/GeneralRoundSharp.lean#L405) [`Spherical.curvature_rounding_witness`](SharpPSD/GeneralRoundSharp.lean#L447) | 任意 k≥2，两个分母的下确界均为 (k−1)μₖ²。另证对每个固定 τ，按 n 归一的下界误差可以任意小。 |

## 定义、非编号结论和证明细节

| 原稿位置 | 对应声明 |
|---|---|
| §1 二元目标、椭圆体与因子化 | [`binaryValue`](SharpPSD/Model.lean#L54) [`opt`](SharpPSD/Model.lean#L56) [`elliptope`](SharpPSD/Model.lean#L42) [`sdp`](SharpPSD/Model.lean#L50) [`objective`](SharpPSD/Model.lean#L48) [`Feasible`](SharpPSD/Model.lean#L38) [`opt_attained`](SharpPSD/Model.lean#L177) [`sdp_attained`](SharpPSD/Model.lean#L154) [`opt_le_sdp`](SharpPSD/Model.lean#L170) |
| §2 切空间和沿逐行大圆的两阶导数 | [`Tangent`](SharpPSD/Model.lean#L40) [`gradient`](SharpPSD/Geodesic.lean#L138) [`hessianForm`](SharpPSD/Model.lean#L68) [`hessianAction`](SharpPSD/Tangent.lean#L147) [`geodesic_objective_derivatives`](SharpPSD/Geodesic.lean#L143) [`hessianAction_form`](SharpPSD/Tangent.lean#L150) [`local_maximum_secondOrder`](SharpPSD/Geodesic.lean#L232) |
| §2 曲率与最大特征值 | [`ConcaveAt`](SharpPSD/Model.lean#L71) [`SecondOrder`](SharpPSD/Model.lean#L74) [`hessian_eigenvalue_le`](SharpPSD/Appendix.lean#L80) [`frame_max_curvature`](SharpPSD/Sharpness.lean#L132) [`rayleigh_counterexample`](SharpPSD/Consequences.lean#L44) |
| §2 投影、Schur 乘积及等号 | [`centerRows_trace`](SharpPSD/MatrixBound.lean#L19) [`normalizedGram_feasible`](SharpPSD/MatrixBound.lean#L26) [`projector_trace_identity`](SharpPSD/MatrixBound.lean#L37) [`certificate_test`](SharpPSD/Certificate.lean#L35) [`certificate_equality`](SharpPSD/Certificate.lean#L121) [`certificate_sign`](SharpPSD/Certificate.lean#L130) |
| §2 局部严格性的四阶项 | [`moment4_linear`](SharpPSD/Noise.lean#L38) [`noise_moments`](SharpPSD/Noise.lean#L120) [`symRad_exact`](SharpPSD/Quartic.lean#L34) [`mean_gain`](SharpPSD/Quartic.lean#L63) [`local_gain_nonpos`](SharpPSD/Nonattainment.lean#L108) |
| §2 对角移位和对偶达到性 | [`upper_dual`](SharpPSD/Symmetric.lean#L15) [`lower_dual`](SharpPSD/Symmetric.lean#L45) [`slack_sub_diagonal`](SharpPSD/Curvature.lean#L255) [`objective_sub_diagonal`](SharpPSD/Curvature.lean#L268) [`sdp_sub_diagonal`](SharpPSD/Curvature.lean#L274) [`scalar_shift_bound`](SharpPSD/MatrixBound.lean#L99) [`least_eigenvalue_bound`](SharpPSD/Consequences.lean#L16) |
| §3 退化行与余下的秩一方向 | [`multiplier_ge_diag`](SharpPSD/CostRank.lean#L66) [`zero_cost_row`](SharpPSD/CostRank.lean#L85) [`rank_gap_matrix`](SharpPSD/RankGap.lean#L165) [`zero_curvature_kernel`](SharpPSD/Auto.lean#L33) |
| §4.1 加权矩、投影和取值 | [`WeightedMoments`](SharpPSD/Weighted.lean#L20) [`weightedCost_apply`](SharpPSD/Weighted.lean#L37) [`weightedMean_range`](SharpPSD/WeightedKernel.lean#L25) [`weightedProjector_range`](SharpPSD/WeightedKernel.lean#L36) [`weighted_dual_psd`](SharpPSD/WeightedKernel.lean#L46) [`weighted_dual_kernel`](SharpPSD/WeightedKernel.lean#L57) [`weightedCost_rank`](SharpPSD/Weighted.lean#L164) [`weightedCost_psd`](SharpPSD/Weighted.lean#L156) [`weightedCost_value`](SharpPSD/Weighted.lean#L88) [`weightedCost_optima`](SharpPSD/Weighted.lean#L271) |
| §4.1 临界成本与已有投影例子的代数关系 | [`critical_cost_overlap`](SharpPSD/FrameValues.lean#L340) |
| §4.2 张成、必要性和对径框架最小性 | [`quadraticSpan_iff_projectorSpan`](SharpPSD/WeightedSpanEq.lean#L83) [`frame_strict_requires_span`](SharpPSD/WeightedSpan.lean#L112) [`simplexFrame_antipodal`](SharpPSD/WeightedSimplex.lean#L113) [`simplex_projectorSpan`](SharpPSD/WeightedSpanEq.lean#L199) [`antipodal_span_bound`](SharpPSD/WeightedSpanEq.lean#L204) [`span_dimension_bound`](SharpPSD/Saddle.lean#L57) |
| §4.2 正好 k(k+1) 行的严格例子与下确界 | [`simplexFrame_strict`](SharpPSD/WeightedSimplex.lean#L244) [`simplex_ratios`](SharpPSD/LocalInfima.lean#L57) [`local_infimum`](SharpPSD/LocalInfima.lean#L101) [`strict_rank_infimum`](SharpPSD/LocalInfima.lean#L107) [`small_strict_infimum`](SharpPSD/LocalInfima.lean#L113) |
| §4.2 对称成本界的锋利性 | [`frame_lower_sdp`](SharpPSD/WeightedStrict.lean#L166) [`range_sharp`](SharpPSD/Saddle.lean#L104) [`range_coefficients`](SharpPSD/Consequences.lean#L64) |
| §4.3 删除零行和同步变号 | [`Active`](SharpPSD/RankClassification.lean#L23) [`signedCost`](SharpPSD/RankClassification.lean#L28) [`signedFactor`](SharpPSD/RankClassification.lean#L25) |
| §5 宽二扫描、单侧极限与正多边形 | [`exists_circle_angles`](SharpPSD/CircleRounding.lean#L113) [`circle_rounding_mean`](SharpPSD/CircleRounding.lean#L253) [`Spherical.boundary_in_scan`](SharpPSD/GeneralRoundInfima.lean#L197) [`polygon_moments`](SharpPSD/PolygonMoments.lean#L173) [`polygon_cut_norm`](SharpPSD/PolygonCuts.lean#L212) [`polygon_cut_value`](SharpPSD/PolygonCuts.lean#L274) [`polygon_cut_ratio`](SharpPSD/PolygonCuts.lean#L281) [`polygon_ratio_tendsto`](SharpPSD/PolygonCuts.lean#L291) |
| §5 球面均值与高维例子 | [`sphereMu`](SharpPSD/GeneralRound.lean#L20) [`Spherical.angular_abs`](SharpPSD/GeneralRoundInfima.lean#L248) [`Spherical.angular_second`](SharpPSD/GeneralRoundInfima.lean#L263) [`Spherical.angular_cross`](SharpPSD/GeneralRoundInfima.lean#L271) [`Spherical.best_attained`](SharpPSD/GeneralRound.lean#L282) [`Spherical.uniform_design`](SharpPSD/GeneralRoundSharp.lean#L236) [`Spherical.best_upper`](SharpPSD/GeneralRoundSharp.lean#L314) |
| §6 讨论 | 复述前述结论，按相应编号定位。 |

## 附录 A 的谱

| 内容 | 对应声明 |
|---|---|
| T 与 Φ 的坐标定义、作用及范数 | [`fourthOperator`](SharpPSD/FourthOperator.lean#L16) [`symmetricMode`](SharpPSD/Spectrum.lean#L20) [`transfer_eq`](SharpPSD/Transfer.lean#L24) [`transfer_cross`](SharpPSD/Transfer.lean#L43) [`transfer_norm`](SharpPSD/Transfer.lean#L55) [`transfer_action`](SharpPSD/Transfer.lean#L168) [`transfer_identity`](SharpPSD/Appendix.lean#L49) [`phi_kernel`](SharpPSD/PhiKernel.lean#L46) |
| 常量切向场、旋转、正交补 | [`phi_orthogonal_constant`](SharpPSD/Appendix.lean#L40) [`complement_iff`](SharpPSD/Appendix.lean#L18) [`hessian_constant_mode`](SharpPSD/Spectrum.lean#L131) [`hessian_rotation_mode`](SharpPSD/Spectrum.lean#L154) [`hessian_zero_moment_mode`](SharpPSD/Spectrum.lean#L190) |
| 单纯形边的关联矩阵与 T 的谱 | [`edgeOuter_gram`](SharpPSD/RankSimplex.lean#L48) [`incidence_vertex`](SharpPSD/RankIncidence.lean#L85) [`simplex_fourth_identity`](SharpPSD/RankSimplex.lean#L97) [`simplex_fourth_charpoly`](SharpPSD/RankSimplex.lean#L115) |
| 坐标轴和立方体的重复次数与四阶矩 | [`explicit_moment_frame`](SharpPSD/MomentFrame.lean#L314) [`transfer_fourth`](SharpPSD/Appendix.lean#L62) [`fourth_quadratic_sum`](SharpPSD/WeightedSpanEq.lean#L155) [`fourth_quadratic_positive`](SharpPSD/WeightedSpanEq.lean#L180) [`fourth_projectorSpan`](SharpPSD/WeightedSpanEq.lean#L195) [`spherical_fourth_charpoly`](SharpPSD/RankFourth.lean#L172) |
| 切空间 Hessian 的完整谱和重数 | [`tangentHessian`](SharpPSD/Transfer.lean#L63) [`hessian_polynomial_identity`](SharpPSD/Transfer.lean#L218) [`spectrumTable`](SharpPSD/FullSpectrum.lean#L20) [`simplex_hessian_charpoly`](SharpPSD/FullSpectrum.lean#L59) [`fourth_hessian_charpoly`](SharpPSD/FullSpectrum.lean#L73) |

特征多项式以实系数多项式表示，`X - C λ` 的幂次给出特征值 λ 的代数重数。公共因子对应常量切向场、旋转和正交补，两种框架各自追加其余因子。相同的根自动合并，重数为零时相应因子等于 1。坐标上的线性序只为不重复枚举无序对，可取 `κ = Fin k`。

