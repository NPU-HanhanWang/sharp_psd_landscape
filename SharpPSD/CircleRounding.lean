module

public import SharpPSD.Curvature
public import SharpPSD.CostRank
public import SharpPSD.Geodesic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Circle rounding via projection onto the first cosine and sine modes.
The proof keeps these two modes by integrating a PSD quadratic residual. -/

@[expose] public section

open scoped BigOperators Matrix Interval
open Finset Matrix MeasureTheory Set Filter
open Real

namespace SharpPSD

noncomputable section

def cutSign (t : ℝ) : ℝ := if 0 ≤ cos t then 1 else -1

private theorem measurable_cutSign : Measurable cutSign := by
  exact Measurable.ite (measurableSet_le measurable_const continuous_cos.measurable)
    measurable_const measurable_const

@[simp] private theorem abs_cutSign (t : ℝ) : |cutSign t| = 1 := by
  unfold cutSign
  split_ifs <;> norm_num

private theorem integrable_bounded_interval {f : ℝ → ℝ} {K : ℝ} (hf : Measurable f)
    (hb : ∀ t, |f t| ≤ K) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (by simp) hf.aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hb t)

private theorem cos_add_interval (d a b : ℝ) :
    (∫ t in a..b, cos (t+d)) = sin (b+d) - sin (a+d) := by
  rw [intervalIntegral.integral_comp_add_right, integral_cos]

private theorem signed_cos_centered (d : ℝ) :
    (∫ t in -(π/2)..(π+π/2), cutSign t * cos (t+d)) = 4*cos d := by
  let f := fun t : ℝ => cutSign t * cos (t+d)
  have hf : ∀ a b, IntervalIntegrable f volume a b := by
    intro a b
    apply integrable_bounded_interval (K := 1)
    · exact measurable_cutSign.mul (continuous_cos.comp (continuous_id.add continuous_const)).measurable
    · intro t
      simp [f, abs_mul, abs_cos_le_one]
  have hp : (∫ t in -(π/2)..(π/2), f t) = ∫ t in -(π/2)..(π/2), cos (t+d) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at ht
    simp [f, cutSign, cos_nonneg_of_mem_Icc ht]
  have hn : (∫ t in (π/2)..(π+π/2), f t) = ∫ t in (π/2)..(π+π/2), -cos (t+d) := by
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]),
      intervalIntegral.integral_of_le (by linarith [pi_pos])]
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp [f, cutSign, (cos_neg_of_pi_div_two_lt_of_lt ht.1 ht.2).not_ge]
  change (∫ t in -(π/2)..(π+π/2), f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf (-(π/2)) (π/2)) (hf (π/2) (π+π/2)),
    hp, hn, intervalIntegral.integral_neg, cos_add_interval, cos_add_interval]
  rw [show π+π/2+d = (d+π/2)+π by ring, show π/2+d = d+π/2 by ring,
    show -(π/2)+d = d-π/2 by ring, sin_add_pi, sin_add_pi_div_two, sin_sub_pi_div_two]
  ring

private theorem signed_cos_full_period (a d : ℝ) :
    (∫ t in a..(a+2*π), cutSign t * cos (t+d)) = 4*cos d := by
  have hp : Function.Periodic (fun t => cutSign t * cos (t + d)) (2*π) := by
    intro t
    simp only [cutSign, cos_add_two_pi, show t + 2*π+d = t+d+2*π by ring]
  rw [hp.intervalIntegral_add_eq a (-(π/2))]
  rw [show -(π/2)+2*π = π+π/2 by ring]
  exact signed_cos_centered d

private theorem cosine_cosine_full_period (a d : ℝ) :
    (∫ t in a..(a+2*π), cos t * cos (t+d)) = π*cos d := by
  have hi : IntervalIntegrable (fun t : ℝ => cos t ^ 2 * cos d) volume a (a+2*π) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hj : IntervalIntegrable (fun t : ℝ => sin t*cos t*sin d) volume a (a+2*π) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have ht (t : ℝ) : cos t * cos (t+d) = cos t ^ 2 * cos d - sin t*cos t*sin d := by
    rw [cos_add]
    ring
  simp_rw [ht]
  rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, integral_cos_sq, integral_sin_mul_cos₁,
    cos_add_two_pi, sin_add_two_pi]
  ring

variable {ι : Type*} [Fintype ι]

def circleFactor (θ : ι → ℝ) : Matrix ι (Fin 2) ℝ :=
  of fun i j => if j = 0 then cos (θ i) else sin (θ i)

omit [Fintype ι] in
theorem circleFactor_gram (θ : ι → ℝ) (i j : ι) :
    gram (circleFactor θ) i j = cos (θ i - θ j) := by
  simp [circleFactor, Fin.sum_univ_two, cos_sub]

omit [Fintype ι] in
theorem circleFactor_feasible (θ : ι → ℝ) : Feasible (circleFactor θ) := by
  intro i
  rw [circleFactor_gram, sub_self, cos_zero]

omit [Fintype ι] in
theorem exists_circle_angles {Y : Matrix ι (Fin 2) ℝ} (hY : Feasible Y) :
    ∃ θ, circleFactor θ = Y := by
  let z (i : ι) : ℂ := ⟨Y i 0, Y i 1⟩
  have hn (i : ι) : ‖z i‖ = 1 := by
    have hs : ‖z i‖^2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      have h : ∑ a : Fin 2, Y i a * Y i a = 1 := hY i
      simpa only [z, Complex.normSq_apply, Fin.sum_univ_two] using h
    nlinarith [norm_nonneg (z i)]
  refine ⟨fun i => Complex.arg (z i), ?_⟩
  ext i a
  fin_cases a
  · have h := Complex.norm_mul_cos_arg (z i)
    simpa [circleFactor, hn i, z] using h
  · have h := Complex.norm_mul_sin_arg (z i)
    simpa [circleFactor, hn i, z] using h

def circleCut (θ : ι → ℝ) (t : ℝ) (i : ι) : ℝ := cutSign (t - θ i)

def firstMode (θ : ι → ℝ) (t : ℝ) (i : ι) : ℝ := (4/π) * cos (t - θ i)

def circleResidual (θ : ι → ℝ) (t : ℝ) (i : ι) : ℝ := circleCut θ t i - firstMode θ t i

omit [Fintype ι] in
private theorem cross_circleCut (θ : ι → ℝ) (i j : ι) :
    (∫ t in 0..(2*π), circleCut θ t i * firstMode θ t j) =
      (16/π) * gram (circleFactor θ) i j := by
  simp only [circleCut, firstMode, circleFactor_gram]
  let g := fun t => cutSign t * cos (t+(θ i-θ j))
  have hg : (fun t => cutSign (t-θ i) * (4/π * cos (t-θ j))) =
      fun t => (4/π) * g (t-θ i) := by
    funext t
    rw [show t-θ j = t-θ i+(θ i-θ j) by ring]
    dsimp [g]
    ring
  rw [hg, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_sub_right (fun t => cutSign t * cos (t+(θ i-θ j)))]
  rw [show 2*π-θ i = (0-θ i)+2*π by ring, signed_cos_full_period]
  ring

omit [Fintype ι] in
private theorem cross_firstMode (θ : ι → ℝ) (i j : ι) :
    (∫ t in 0..(2*π), firstMode θ t i * firstMode θ t j) =
      (16/π) * gram (circleFactor θ) i j := by
  simp only [firstMode, circleFactor_gram]
  let g := fun t => cos t * cos (t+(θ i-θ j))
  have hg : (fun t => (4/π * cos (t-θ i)) * (4/π * cos (t-θ j))) =
      fun t => (4/π)^2 * g (t-θ i) := by
    funext t
    rw [show t-θ j = t-θ i+(θ i-θ j) by ring]
    dsimp [g]
    ring
  rw [hg, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_sub_right (fun t => cos t * cos (t+(θ i-θ j)))]
  rw [show 2*π-θ i = (0-θ i)+2*π by ring, cosine_cosine_full_period]
  have hp := pi_pos.ne'
  field_simp
  ring

private def BoundedMeasurable (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ ∃ K, ∀ t, |f t| ≤ K

private theorem BoundedMeasurable.mul {f g : ℝ → ℝ} (hf : BoundedMeasurable f)
    (hg : BoundedMeasurable g) : BoundedMeasurable (fun t => f t * g t) := by
  obtain ⟨hm, A, hA⟩ := hf
  obtain ⟨hn, B, hB⟩ := hg
  refine ⟨hm.mul hn, A*B, fun t => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hA t) (hB t) (abs_nonneg _) ((abs_nonneg _).trans (hA t))

private theorem BoundedMeasurable.integrable {f : ℝ → ℝ} (hf : BoundedMeasurable f) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  obtain ⟨hm, K, hK⟩ := hf
  exact integrable_bounded_interval hm hK a b

omit [Fintype ι] in
private theorem cut_boundedMeasurable (θ : ι → ℝ) (i : ι) :
    BoundedMeasurable (fun t => circleCut θ t i) :=
  ⟨measurable_cutSign.comp (continuous_id.sub continuous_const).measurable, 1, by simp [circleCut]⟩

omit [Fintype ι] in
private theorem mode_boundedMeasurable (θ : ι → ℝ) (i : ι) :
    BoundedMeasurable (fun t => firstMode θ t i) := by
  refine BoundedMeasurable.mul ⟨measurable_const, |4/π|, fun t => le_rfl⟩ ?_
  exact ⟨(continuous_cos.comp (continuous_id.sub continuous_const)).measurable, 1,
    fun _ => abs_cos_le_one _⟩

omit [Fintype ι] in
private theorem residual_boundedMeasurable (θ : ι → ℝ) (i : ι) :
    BoundedMeasurable (fun t => circleResidual θ t i) := by
  obtain ⟨hm, A, hA⟩ := cut_boundedMeasurable θ i
  obtain ⟨hn, B, hB⟩ := mode_boundedMeasurable θ i
  refine ⟨hm.sub hn, A+B, fun t => ?_⟩
  exact (abs_sub _ _).trans (add_le_add (hA t) (hB t))

omit [Fintype ι] in
private theorem residual_integral (θ : ι → ℝ) (i j : ι) :
    (∫ t in 0..(2*π), circleResidual θ t i * circleResidual θ t j) =
      (∫ t in 0..(2*π), circleCut θ t i * circleCut θ t j) -
        (16/π) * gram (circleFactor θ) i j := by
  let T := 2*π
  let x := fun t i => circleCut θ t i
  let p := fun t i => firstMode θ t i
  have hxx := ((cut_boundedMeasurable θ i).mul (cut_boundedMeasurable θ j)).integrable 0 T
  have hxp := ((cut_boundedMeasurable θ i).mul (mode_boundedMeasurable θ j)).integrable 0 T
  have hpx := ((mode_boundedMeasurable θ i).mul (cut_boundedMeasurable θ j)).integrable 0 T
  have hpp := ((mode_boundedMeasurable θ i).mul (mode_boundedMeasurable θ j)).integrable 0 T
  have hc (t : ℝ) : circleResidual θ t i * circleResidual θ t j =
    (x t i * x t j - x t i * p t j) - (p t i * x t j - p t i * p t j) := by
    dsimp [circleResidual, x, p]
    ring
  simp only [hc]
  rw [intervalIntegral.integral_sub (hxx.sub hxp) (hpx.sub hpp),
    intervalIntegral.integral_sub hxx hxp, intervalIntegral.integral_sub hpx hpp]
  have hswap : (∫ t in 0..T, p t i * x t j) = (16/π) * gram (circleFactor θ) i j := by
    simp only [p, x, mul_comm (firstMode θ _ i), T, cross_circleCut, circleFactor_gram]
    rw [← cos_neg (θ i - θ j), neg_sub]
  change _ - (∫ t in 0..T, circleCut θ t i * firstMode θ t j) -
    ((∫ t in 0..T, p t i * x t j) - ∫ t in 0..T, firstMode θ t i * firstMode θ t j) = _
  rw [hswap, cross_circleCut, cross_firstMode]
  ring

private theorem integral_binaryValue (Q : Matrix ι ι ℝ) (f : ℝ → ι → ℝ)
    (hf : ∀ i, BoundedMeasurable (fun t => f t i)) :
    (∫ t in 0..(2*π), binaryValue Q (f t)) =
      ∑ i, ∑ j, Q i j * ∫ t in 0..(2*π), f t i * f t j := by
  have hi (i j : ι) : IntervalIntegrable (fun t => Q i j * (f t i * f t j)) volume 0 (2*π) :=
    (((hf i).mul (hf j)).integrable 0 (2*π)).const_mul _
  simp only [binaryValue, pairing, vecMulVec_apply]
  have hrow (i : ι) : IntervalIntegrable (fun t => ∑ j, Q i j * (f t i * f t j)) volume 0 (2*π) := by
    convert (IntervalIntegrable.sum univ fun j _ => hi i j) using 1
    funext t
    rw [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hrow i)]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => hi i j)]
  simp only [intervalIntegral.integral_const_mul]

/-- The expectation in Theorem 5.1, with the expectation expressed as normalized integration over a period. -/
theorem circle_rounding_mean {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (θ : ι → ℝ) :
    (8/π^2) * objective Q (circleFactor θ) ≤
      (1/(2*π)) * ∫ t in 0..(2*π), binaryValue Q (circleCut θ t) := by
  have hres (t : ℝ) : 0 ≤ binaryValue Q (circleResidual θ t) := by
    rw [binaryValue_eq_quadratic]
    simpa [quadratic] using hQ.dotProduct_mulVec_nonneg (circleResidual θ t)
  have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) (by positivity : 0 ≤ 2*π) hres
  rw [integral_binaryValue Q _ (residual_boundedMeasurable θ)] at hn
  simp only [residual_integral, mul_sub, sum_sub_distrib] at hn
  rw [integral_binaryValue Q _ (cut_boundedMeasurable θ)]
  have hh : (∑ i, ∑ j, Q i j * ((16/π) * gram (circleFactor θ) i j)) =
      (16/π) * objective Q (circleFactor θ) := by
    simp only [mul_left_comm (Q _ _) (16/π), ← mul_sum, objective, pairing]
  rw [hh] at hn
  have hdiv := (le_div_iff₀ (show 0 < 2*π by positivity)).2
    (show (8/π^2) * objective Q (circleFactor θ) * (2*π) ≤
        ∑ i, ∑ j, Q i j * ∫ t in 0..(2*π), circleCut θ t i * circleCut θ t j by
      rw [show (8/π^2) * objective Q (circleFactor θ) * (2*π) =
        (16/π) * objective Q (circleFactor θ) by field_simp; ring]
      exact sub_nonneg.mp hn)
  simpa only [div_eq_mul_inv, one_mul, mul_comm ((2*π)⁻¹)] using hdiv

def scanPhases (θ : ι → ℝ) : Set ℝ :=
  {t | t ∈ Set.Ioo 0 (2*π) ∧ ∀ i, cos (t-θ i) ≠ 0}

private theorem nonboundary_ae (θ : ι → ℝ) :
    ∀ᵐ t : ℝ ∂volume, ∀ i, cos (t-θ i) ≠ 0 := by
  rw [ae_iff]
  apply Set.Countable.measure_zero
  have hc (i : ι) : {t : ℝ | cos (t-θ i) = 0}.Countable := by
    refine (Set.countable_range (fun k : ℤ => θ i + (2*k+1)*π/2)).mono ?_
    intro t ht
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp ht
    exact ⟨k, by linarith⟩
  refine (Set.countable_iUnion hc).mono ?_
  intro t ht
  change ¬ ∀ i, cos (t-θ i) ≠ 0 at ht
  push Not at ht
  exact Set.mem_iUnion.mpr ht

private theorem scan_ae (θ : ι → ℝ) :
    ∀ᵐ t : ℝ ∂volume.restrict (Set.Icc 0 (2*π)), t ∈ scanPhases θ := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,
    ae_restrict_of_ae (nonboundary_ae θ)] with t ht h
  exact ⟨ht, h⟩

private theorem scan_nonempty (θ : ι → ℝ) : (scanPhases θ).Nonempty := by
  have h := scan_ae θ
  have hμ : volume (Set.Icc 0 (2*π)) ≠ 0 := by
    rw [Real.volume_Icc]
    rw [sub_zero]
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2*π)).ne'
  let μ := volume.restrict (Set.Icc 0 (2*π))
  have hn : μ ≠ 0 := by
    intro hzero
    apply hμ
    have hz := congrArg (fun ν : Measure ℝ => ν Set.univ) hzero
    simpa [μ] using hz
  have : NeBot (ae μ) := ae_neBot.mpr hn
  exact h.exists

private theorem integral_cut_le_best (θ : ι → ℝ) (Q : Matrix ι ι ℝ) {v : ℝ}
    (hv : ∀ t ∈ scanPhases θ, binaryValue Q (circleCut θ t) ≤ v) :
    (1/(2*π)) * (∫ t in 0..(2*π), binaryValue Q (circleCut θ t)) ≤ v := by
  have hI : IntervalIntegrable (fun t => binaryValue Q (circleCut θ t)) volume 0 (2*π) := by
    have h (i j : ι) := (((cut_boundedMeasurable θ i).mul
      (cut_boundedMeasurable θ j)).integrable 0 (2*π)).const_mul (Q i j)
    simp only [binaryValue, pairing, vecMulVec_apply]
    have hrow (i : ι) : IntervalIntegrable (fun t => ∑ j, Q i j * (circleCut θ t i * circleCut θ t j))
        volume 0 (2*π) := by
      convert IntervalIntegrable.sum univ (fun j _ => h i j) using 1
      funext t
      rw [Finset.sum_apply]
    convert (IntervalIntegrable.sum univ fun i _ => hrow i) using 1
    funext t
    rw [Finset.sum_apply]
  have hm : (∫ t in 0..(2*π), binaryValue Q (circleCut θ t)) ≤ 2*π*v := by
    have hi := intervalIntegral.integral_mono_ae_restrict (by positivity : 0 ≤ 2*π)
      hI intervalIntegrable_const ((scan_ae θ).mono fun t ht => hv t ht)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hi
  rw [one_div, ← div_eq_inv_mul]
  exact (div_le_iff₀ (by positivity : 0 < 2*π)).2 (by linarith)

/-- The best nonboundary phase is attained and has value at least the period mean. -/
theorem best_circle_cut (θ : ι → ℝ) (Q : Matrix ι ι ℝ) :
    ∃ t ∈ scanPhases θ,
      (∀ s ∈ scanPhases θ, binaryValue Q (circleCut θ s) ≤ binaryValue Q (circleCut θ t)) ∧
      (1/(2*π)) * (∫ s in 0..(2*π), binaryValue Q (circleCut θ s)) ≤ binaryValue Q (circleCut θ t) := by
  classical
  let value := fun t => binaryValue Q (circleCut θ t)
  let B := value '' scanPhases θ
  have hfin : B.Finite := by
    let vals := fun f : ι → Bool => binaryValue Q (fun i => if f i then 1 else -1)
    refine (Set.finite_range vals).subset ?_
    rintro _ ⟨t, _, rfl⟩
    refine ⟨fun i => decide (0 ≤ cos (t-θ i)), ?_⟩
    apply congrArg (binaryValue Q)
    funext i
    by_cases h : 0 ≤ cos (t-θ i) <;> simp [circleCut, cutSign, h]
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨t, ht⟩ := scan_nonempty θ
    exact ⟨value t, hfin.mem_toFinset.mpr ⟨t, ht, rfl⟩⟩
  obtain ⟨v, hmem, hmax⟩ := Finset.exists_max_image hfin.toFinset id hne
  obtain ⟨t, ht, rfl⟩ := hfin.mem_toFinset.mp hmem
  have hh (s : ℝ) (hs : s ∈ scanPhases θ) : value s ≤ value t :=
    hmax _ (hfin.mem_toFinset.mpr ⟨s, hs, rfl⟩)
  exact ⟨t, ht, hh, integral_cut_le_best θ Q hh⟩

variable [DecidableEq ι]

/-- The lower guarantee in Theorem 5.1 for the best nonboundary cut. -/
theorem width_two_scan_bound {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (θ : ι → ℝ) {τ : ℝ}
    (hτ : ConcaveAt Q (circleFactor θ) τ) :
    ∃ t ∈ scanPhases θ,
      (∀ s ∈ scanPhases θ, binaryValue Q (circleCut θ s) ≤ binaryValue Q (circleCut θ t)) ∧
      (4/π^2)*sdp Q - 4*(Fintype.card ι : ℝ)*τ/π^2 ≤ binaryValue Q (circleCut θ t) := by
  obtain ⟨t, ht, hmax, hmean⟩ := best_circle_cut θ Q
  refine ⟨t, ht, hmax, ?_⟩
  have h := curvature_bound hQ (circleFactor_feasible θ) (by simp) hτ
  norm_num at h
  have hbase : (1/2) * sdp Q - (Fintype.card ι : ℝ)*τ/2 ≤ objective Q (circleFactor θ) := by
    linarith
  have hh := mul_le_mul_of_nonneg_left hbase (show 0 ≤ 8/π^2 by positivity)
  apply le_trans _ ((circle_rounding_mean hQ θ).trans hmean)
  convert hh using 1
  ring

theorem width_two_at_exact_local_maximum {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (θ : ι → ℝ)
    (hl : IsLocalMaxOn (objective Q) {W : Matrix ι (Fin 2) ℝ | Feasible W} (circleFactor θ)) :
    ∃ t ∈ scanPhases θ,
      (∀ s ∈ scanPhases θ, binaryValue Q (circleCut θ s) ≤ binaryValue Q (circleCut θ t)) ∧
      (4/π^2) * opt Q ≤ binaryValue Q (circleCut θ t) := by
  have h2 := local_maximum_secondOrder hQ.isHermitian (circleFactor_feasible θ) hl
  obtain ⟨t, ht, hmax, hb⟩ := width_two_scan_bound hQ θ h2.2
  simp only [mul_zero, zero_div, sub_zero] at hb
  exact ⟨t, ht, hmax, (mul_le_mul_of_nonneg_left (opt_le_sdp Q) (by positivity)).trans hb⟩

end
end SharpPSD
