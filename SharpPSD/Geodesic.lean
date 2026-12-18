module

public import SharpPSD.Tangent
public import SharpPSD.FrameValues
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Derivative verification along the rowwise great circles of the product of spheres. -/

@[expose] public section

open scoped BigOperators Matrix Topology
open Finset Matrix

namespace SharpPSD

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def rowSpeed (V : Matrix ι κ ℝ) (i : ι) : ℝ := Real.sqrt (gram V i i)

omit [Fintype ι] in
private theorem rowSpeed_sq (V : Matrix ι κ ℝ) (i : ι) :
    rowSpeed V i ^ 2 = gram V i i :=
  Real.sq_sqrt (sum_nonneg fun a _ => mul_self_nonneg (V i a))

omit [Fintype ι] in
private theorem row_eq_zero_of_speed_eq_zero {V : Matrix ι κ ℝ} {i : ι}
    (h : rowSpeed V i = 0) (a : κ) : V i a = 0 := by
  have hzero : gram V i i = 0 := by rw [← rowSpeed_sq, h, zero_pow (by decide)]
  have hs : V i a * V i a ≤ gram V i i :=
    single_le_sum (f := fun a => V i a * V i a) (fun b _ => mul_self_nonneg _) (mem_univ a)
  rw [hzero] at hs
  nlinarith [sq_nonneg (V i a)]

def sphereCurve (Y V : Matrix ι κ ℝ) (t : ℝ) : Matrix ι κ ℝ :=
  of fun i a => Real.cos (rowSpeed V i * t) * Y i a +
    Real.sin (rowSpeed V i * t) / rowSpeed V i * V i a

def sphereVelocity (Y V : Matrix ι κ ℝ) (t : ℝ) : Matrix ι κ ℝ :=
  of fun i a => -(rowSpeed V i * Real.sin (rowSpeed V i * t)) * Y i a +
    Real.cos (rowSpeed V i * t) * V i a

omit [Fintype ι] in
@[simp] theorem sphereCurve_zero (Y V : Matrix ι κ ℝ) : sphereCurve Y V 0 = Y := by
  ext i a
  simp [sphereCurve]

omit [Fintype ι] in
@[simp] theorem sphereVelocity_zero (Y V : Matrix ι κ ℝ) : sphereVelocity Y V 0 = V := by
  ext i a
  simp [sphereVelocity]

omit [Fintype ι] in
theorem sphereCurve_feasible {Y V : Matrix ι κ ℝ} (hY : Feasible Y) (hV : Tangent Y V) (t : ℝ) :
    Feasible (sphereCurve Y V t) := by
  intro i
  let r := rowSpeed V i
  by_cases hr : r = 0
  · change rowSpeed V i = 0 at hr
    simp only [gram_apply, sphereCurve, of_apply, hr, zero_mul, Real.cos_zero, one_mul,
      Real.sin_zero, zero_div, add_zero]
    exact hY i
  · let c := Real.cos (r*t)
    let s := Real.sin (r*t)
    have hpoint (a : κ) :
        (c * Y i a + s/r * V i a) * (c * Y i a + s/r * V i a) =
          c^2 * (Y i a * Y i a) + (2*c*(s/r)) * (Y i a * V i a) +
            (s/r)^2 * (V i a * V i a) := by ring
    have hy : ∑ a, Y i a * Y i a = 1 := hY i
    have hv : ∑ a, Y i a * V i a = 0 := hV i
    have hs : ∑ a, V i a * V i a = r^2 := (rowSpeed_sq V i).symm
    change (∑ a, (c * Y i a + s/r * V i a) * (c * Y i a + s/r * V i a)) = 1
    simp only [hpoint, sum_add_distrib, ← mul_sum, hy, hv, hs, mul_one, mul_zero, add_zero]
    have he : (s/r)^2 * r^2 = s^2 := by rw [← mul_pow, div_mul_cancel₀ _ hr]
    rw [he]
    exact Real.cos_sq_add_sin_sq (r*t)

omit [Fintype ι] in
theorem sphereCurve_hasDerivAt (Y V : Matrix ι κ ℝ) (i : ι) (a : κ) (t : ℝ) :
    HasDerivAt (fun t => sphereCurve Y V t i a) (sphereVelocity Y V t i a) t := by
  let r := rowSpeed V i
  have hr : HasDerivAt (fun t : ℝ => r*t) r t := by simpa using (hasDerivAt_id t).const_mul r
  change HasDerivAt (fun t => Real.cos (r*t) * Y i a + Real.sin (r*t)/r * V i a)
    (-(r*Real.sin (r*t))*Y i a + Real.cos (r*t)*V i a) t
  convert (hr.cos.mul_const (Y i a)).add ((hr.sin.div_const r).mul_const (V i a)) using 1
  by_cases h : r = 0
  · have hv := row_eq_zero_of_speed_eq_zero h a
    simp [h, hv]
  · rw [mul_div_cancel_right₀ _ h]
    ring

omit [Fintype ι] in
theorem sphereVelocity_hasDerivAt (Y V : Matrix ι κ ℝ) (i : ι) (a : κ) (t : ℝ) :
    HasDerivAt (fun t => sphereVelocity Y V t i a)
      (-(gram V i i) * sphereCurve Y V t i a) t := by
  let r := rowSpeed V i
  have hr : HasDerivAt (fun t : ℝ => r*t) r t := by simpa using (hasDerivAt_id t).const_mul r
  change HasDerivAt (fun t => -(r*Real.sin (r*t))*Y i a + Real.cos (r*t)*V i a)
    (-(gram V i i) * (Real.cos (r*t)*Y i a + Real.sin (r*t)/r*V i a)) t
  convert ((hr.sin.const_mul r).neg.mul_const (Y i a)).add (hr.cos.mul_const (V i a)) using 1
  rw [← rowSpeed_sq]
  change -(r^2) * (Real.cos (r*t)*Y i a + Real.sin (r*t)/r*V i a) = _
  by_cases h : r = 0
  · simp [h]
  · field_simp
    ring

private theorem bilinear_hasDerivAt (Q : Matrix ι ι ℝ)
    {U W : ℝ → Matrix ι κ ℝ} {U' W' : Matrix ι κ ℝ} {t : ℝ}
    (hU : ∀ i a, HasDerivAt (fun s => U s i a) (U' i a) t)
    (hW : ∀ i a, HasDerivAt (fun s => W s i a) (W' i a) t) :
    HasDerivAt (fun s => pairing (U s) (Q * W s))
      (pairing U' (Q * W t) + pairing (U t) (Q * W')) t := by
  have hprod (i : ι) (a : κ) :
      HasDerivAt (fun s => (U s) i a * (Q * W s) i a)
        (U' i a * (Q * W t) i a + U t i a * (Q * W') i a) t := by
    have hd : HasDerivAt (fun s => (Q*W s) i a) ((Q*W') i a) t := by
      simp only [Matrix.mul_apply]
      exact HasDerivAt.fun_sum fun j _ => (hW j a).const_mul (Q i j)
    exact (hU i a).mul hd
  simpa only [pairing, sum_add_distrib] using
    (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun a _ => hprod i a)

theorem objective_hasDerivAt {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian)
    {Y : ℝ → Matrix ι κ ℝ} {V : Matrix ι κ ℝ} {t : ℝ}
    (hY : ∀ i a, HasDerivAt (fun s => Y s i a) (V i a) t) :
    HasDerivAt (fun s => objective Q (Y s)) (2 * pairing V (Q*Y t)) t := by
  have hd := bilinear_hasDerivAt Q hY hY
  simp only [pairing_mul_right] at hd
  rw [← pairing_mul_swap hQ V (Y t), ← two_mul] at hd
  exact hd

variable [DecidableEq ι]

def gradient (Q : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  (-2 : ℝ) • (slack Q Y * Y)

/-- The two derivatives along a sphere geodesic at its origin, as in the
manuscript's gradient and Hessian identities. -/
theorem geodesic_objective_derivatives {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian)
    {Y V : Matrix ι κ ℝ} (hV : Tangent Y V) :
    HasDerivAt (fun t => objective Q (sphereCurve Y V t)) (pairing V (gradient Q Y)) 0 ∧
    HasDerivAt (fun t => deriv (fun s => objective Q (sphereCurve Y V s)) t)
      (hessianForm Q Y V) 0 := by
  have hd (t : ℝ) := objective_hasDerivAt hQ (sphereCurve_hasDerivAt Y V · · t)
  have hd0 (i : ι) : ∑ j, V i j * (diagonal (multiplier Q Y) * Y) i j = 0 := by
    simp only [diagonal_mul, mul_left_comm (V i _) (multiplier Q Y i), ← mul_sum]
    have he : ∑ j, V i j * Y i j = 0 := by simpa only [mul_comm] using hV i
    simp [he]
  have hDiag : pairing V (diagonal (multiplier Q Y) * Y) = 0 := by
    simp only [pairing, hd0, sum_const_zero]
  constructor
  · have hg : pairing V (gradient Q Y) = 2 * pairing V (Q*Y) := by
      rw [gradient, pairing_smul_right, slack, Matrix.sub_mul, pairing_sub_right, hDiag]
      ring
    rw [hg]
    simpa only [sphereCurve_zero, sphereVelocity_zero] using hd 0
  · let Acc : Matrix ι κ ℝ := of fun i a => -(gram V i i) * Y i a
    have hAcc (i : ι) (a : κ) :
        HasDerivAt (fun t => sphereVelocity Y V t i a) (Acc i a) 0 := by
      simpa only [sphereCurve_zero, Acc, of_apply] using sphereVelocity_hasDerivAt Y V i a 0
    have hCalc := (bilinear_hasDerivAt Q hAcc (sphereCurve_hasDerivAt Y V · · 0)).const_mul 2
    have he (t : ℝ) := (hd t).deriv
    simp_rw [he]
    rw [sphereCurve_zero, sphereVelocity_zero] at hCalc
    have hp : pairing Acc (Q*Y) = -(∑ i, multiplier Q Y i * gram V i i) := by
      simp only [pairing, Acc, of_apply, neg_mul, sum_neg_distrib]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [multiplier_eq_rowDot, sum_mul]
      apply sum_congr rfl
      intro j _
      ring
    have hh : 2 * (pairing Acc (Q*Y) + pairing V (Q*V)) = hessianForm Q Y V := by
      rw [hp, pairing_mul_right, hessianForm, slack, pairing_sub_left, pairing_diagonal]
      ring
    rwa [hh] at hCalc

omit [Fintype ι] [DecidableEq ι] in
private theorem sphereCurve_continuous (Y V : Matrix ι κ ℝ) : Continuous (sphereCurve Y V) := by
  exact continuous_pi fun i => continuous_pi fun a => by
    change Continuous (fun t : ℝ => Real.cos (rowSpeed V i*t) * Y i a +
      Real.sin (rowSpeed V i*t)/rowSpeed V i * V i a)
    fun_prop

theorem gradient_tangent {Y : Matrix ι κ ℝ} (hY : Feasible Y) (Q : Matrix ι ι ℝ) :
    Tangent Y (gradient Q Y) := by
  intro i
  have hy : ∑ a, Y i a * Y i a = 1 := hY i
  have h : ∑ a, Y i a * (slack Q Y * Y) i a = 0 := by
    rw [slack, Matrix.sub_mul]
    simp only [Matrix.sub_apply, mul_sub, sum_sub_distrib, diagonal_mul,
      mul_left_comm (Y i _) (multiplier Q Y i), ← mul_sum, hy, mul_one, ← multiplier_eq_rowDot,
      sub_self]
  simp only [gradient, Matrix.smul_apply, smul_eq_mul, mul_left_comm (Y i _) (-2), ← mul_sum, h,
    mul_zero]

private theorem scalar_localMax_second_nonpos {f : ℝ → ℝ} {q : ℝ} (h : IsLocalMax f 0)
    (hd : Differentiable ℝ f) (hq : HasDerivAt (deriv f) q 0) : q ≤ 0 := by
  by_contra! hp
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hq).2.eventually
    (Ioi_mem_nhds hp : Set.Ioi 0 ∈ 𝓝 q)
  obtain ⟨ε, hε, hpos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  obtain ⟨δ, hδ, hle⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (nhdsWithin_le_nhds h)
  change 0 < ε at hε
  change 0 < δ at hδ
  let t := min ε δ / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htε : t < ε := (show t < min ε δ by dsimp [t]; linarith [lt_min hε hδ]).trans_le
    (min_le_left _ _)
  have htδ : t < δ := (show t < min ε δ by dsimp [t]; linarith [lt_min hε hδ]).trans_le
    (min_le_right _ _)
  have hft : f t ≤ f 0 := hle ⟨ht, htδ⟩
  obtain ⟨u, hu, hDu⟩ := exists_deriv_eq_slope f ht hd.continuous.continuousOn hd.differentiableOn
  have huε : u ∈ Set.Ioo 0 ε := ⟨hu.1, hu.2.trans htε⟩
  have hpD : 0 < slope (deriv f) 0 u := hpos huε
  rw [slope_def_field, h.deriv_eq_zero, sub_zero, sub_zero] at hpD
  have hp' : 0 < deriv f u := by
    have h' := (lt_div_iff₀ (show 0 < u from hu.1)).mp hpD
    simpa only [zero_mul] using h'
  have hn : deriv f u ≤ 0 := by
    rw [hDu, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hft) ht.le
  exact hp'.not_ge hn

/-- A local maximum in the relative topology satisfies both coordinate conditions
used in the curvature and cost-rank results. -/
theorem local_maximum_secondOrder {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian)
    {Y : Matrix ι κ ℝ} (hY : Feasible Y)
    (hm : IsLocalMaxOn (objective Q) {W : Matrix ι κ ℝ | Feasible W} Y) :
    SecondOrder Q Y := by
  have hcurve (V : Matrix ι κ ℝ) (hV : Tangent Y V) :
      IsLocalMax (fun t => objective Q (sphereCurve Y V t)) 0 := by
    have hm' : IsLocalMaxOn (objective Q) {W : Matrix ι κ ℝ | Feasible W}
        (sphereCurve Y V 0) := by simpa only [sphereCurve_zero] using hm
    have h := hm'.comp_continuousOn (s := Set.univ)
      (fun t _ => sphereCurve_feasible hY hV t) (sphereCurve_continuous Y V).continuousOn
      (Set.mem_univ 0)
    exact isLocalMaxOn_univ_iff.mp h
  constructor
  · have ht := gradient_tangent hY Q
    have hd := (geodesic_objective_derivatives hQ ht).1
    have hz := (hcurve _ ht).deriv_eq_zero
    rw [hd.deriv] at hz
    have hg := (pairing_self_eq_zero _).mp hz
    unfold gradient at hg
    exact (smul_eq_zero.mp hg).resolve_left (by norm_num)
  · intro V ht
    rw [zero_mul]
    apply scalar_localMax_second_nonpos (hcurve V ht) _ (geodesic_objective_derivatives hQ ht).2
    intro t
    exact (objective_hasDerivAt hQ (sphereCurve_hasDerivAt Y V · · t)).differentiableAt

end
end SharpPSD
