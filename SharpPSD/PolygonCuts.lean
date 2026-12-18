module

public import SharpPSD.PolygonMoments
public import SharpPSD.LocalMaximum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Exact values of the nonboundary cuts of the even regular polygon. -/

@[expose] public section

open scoped BigOperators Matrix Topology
open Finset Matrix Real Filter

namespace SharpPSD

noncomputable section

private theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < polygonStep n := by
  unfold polygonStep
  positivity

private theorem step_mul_card {n : ℕ} (hn : 0 < n) : (n : ℝ) * polygonStep n = 2*π := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold polygonStep
  field_simp

private theorem step_mul_half {m : ℕ} (hm : 0 < m) : (m : ℝ) * polygonStep (m+m) = π := by
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold polygonStep
  push_cast
  field_simp
  ring

private def cyclicShift (n : ℕ) [NeZero n] (k : ℕ) : Fin n ≃ Fin n :=
  Equiv.addRight (Fin.ofNat n k)

private theorem cyclicShift_val {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (cyclicShift n k i).val = (i.val+k) % n := by
  change (i + Fin.ofNat n k).val = _
  rw [Fin.val_add, Fin.val_ofNat]
  exact Nat.add_mod_mod _ _ _

private theorem cos_shift {n : ℕ} [NeZero n] (k : ℕ) (t : ℝ) (i : Fin n) :
    cos (t - polygonAngle n (cyclicShift n k i)) =
      cos ((t + 2*π - k*polygonStep n) - polygonAngle n i) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hw : (((i.val+k)%n : ℕ) : ℝ) + n * (((i.val+k)/n : ℕ) : ℝ) =
      (i.val:ℝ)+k := by exact_mod_cast Nat.mod_add_div (i.val+k) n
  have h := congrArg (fun x : ℝ => x * polygonStep n) hw
  rw [add_mul, add_mul, mul_comm (n:ℝ), mul_assoc, step_mul_card hn] at h
  rw [← cos_add_two_pi (t - polygonAngle n (cyclicShift n k i)),
    ← cos_add_nat_mul_two_pi ((t + 2*π - k*polygonStep n) - polygonAngle n i) ((i.val+k)/n)]
  congr 1
  simp only [polygonAngle, cyclicShift_val]
  linarith

private theorem root_shift {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    polygonRoot n ^ (cyclicShift n k i).val = polygonRoot n ^ k * polygonRoot n ^ i.val := by
  have hζ := polygonRoot_primitive (NeZero.ne n)
  rw [cyclicShift_val, ← pow_add, Nat.add_comm k]
  conv_rhs => rw [← Nat.mod_add_div (i.val+k) n]
  rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

private theorem centered_phase {m : ℕ} (hm : 3 ≤ m) {t : ℝ}
    (ht : t ∈ scanPhases (polygonAngle (m+m))) :
    ∃ k : ℕ, π/2 - polygonStep (m+m) < t + 2*π - k*polygonStep (m+m) ∧
      t + 2*π - k*polygonStep (m+m) < π/2 := by
  have : NeZero (m+m) := ⟨by omega⟩
  let d := polygonStep (m+m)
  have hd : 0 < d := step_pos (by omega)
  have ht0 : 0 < t := ht.1.1
  let x := (t + 3*π/2)/d
  let k := ⌊x⌋₊ + 1
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hlo := Nat.floor_le hx
  have hhi := Nat.lt_floor_add_one x
  change x < (⌊x⌋₊ : ℝ) + 1 at hhi
  have hu : t+3*π/2 < (k:ℝ)*d := by
    apply (div_lt_iff₀ hd).mp
    change x < (k:ℝ)
    simpa [k] using hhi
  have hl : (⌊x⌋₊:ℝ)*d ≤ t+3*π/2 := (le_div_iff₀ hd).mp hlo
  have hstep : (m:ℝ)*d = π := step_mul_half (by omega)
  have heq : (k:ℝ)*d = (⌊x⌋₊:ℝ)*d+d := by simp [k, Nat.cast_add, add_mul]
  refine ⟨k, ?_, by change t+2*π-(k:ℝ)*d < π/2; linarith⟩
  change π/2-d < t+2*π-(k:ℝ)*d
  by_contra! h
  have he : t+2*π-(k:ℝ)*d = π/2-d := by linarith
  let i : Fin (m+m) := ⟨m-1, by omega⟩
  have hangle : polygonAngle (m+m) i = π-d := by
    change ((m-1 : ℕ):ℝ) * d = _
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, sub_mul, one_mul, hstep]
  have hz := cos_shift k t i
  change cos (t - polygonAngle (m+m) (cyclicShift (m+m) k i)) =
    cos ((t+2*π-(k:ℝ)*d) - polygonAngle (m+m) i) at hz
  rw [he, hangle, show π/2-d-(π-d) = -(π/2) by ring, cos_neg, cos_pi_div_two] at hz
  exact ht.2 _ hz

private theorem canonical_cut {m : ℕ} (hm : 3 ≤ m) {φ : ℝ}
    (hl : π/2 - polygonStep (m+m) < φ) (hu : φ < π/2) (i : Fin (m+m)) :
    circleCut (polygonAngle (m+m)) φ i = if i.val < m then 1 else -1 := by
  let d := polygonStep (m+m)
  have hd : 0 < d := step_pos (by omega)
  have hmD : (m:ℝ)*d = π := step_mul_half (by omega)
  have hN : ((m+m : ℕ):ℝ)*d = 2*π := step_mul_card (by omega)
  have hi : (i.val:ℝ) ≤ (m+m-1 : ℕ) := by exact_mod_cast (show i.val ≤ m+m-1 by omega)
  have him : ((m+m-1 : ℕ):ℝ) * d = 2*π-d := by
    rw [Nat.cast_sub (by omega : 1 ≤ m+m), Nat.cast_one, sub_mul, one_mul, hN]
  change π/2-d < φ at hl
  change cutSign (φ-i.val*d) = _
  by_cases h : i.val < m
  · have hle : (i.val:ℝ) ≤ (m-1:ℕ) := by exact_mod_cast (show i.val ≤ m-1 by omega)
    have hb := mul_le_mul_of_nonneg_right hle hd.le
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, sub_mul, one_mul, hmD] at hb
    have hp1 : -(π/2) < φ-i.val*d := by linarith
    have hp2 : φ-i.val*d < π/2 := by linarith [show 0 ≤ (i.val:ℝ)*d by positivity]
    simp [cutSign, h, (cos_pos_of_mem_Ioo ⟨hp1, hp2⟩).le]
  · have hle : (m:ℝ) ≤ i.val := by exact_mod_cast (show m ≤ i.val by omega)
    have hb := mul_le_mul_of_nonneg_right hle hd.le
    rw [hmD] at hb
    have hb' := mul_le_mul_of_nonneg_right hi hd.le
    rw [him] at hb'
    have hn1 : π/2 < -(φ-i.val*d) := by linarith
    have hn2 : -(φ-i.val*d) < π+π/2 := by linarith
    have hneg : cos (φ-i.val*d) < 0 := by
      rw [← cos_neg]
      exact cos_neg_of_pi_div_two_lt_of_lt hn1 hn2
    simp [cutSign, h, hneg.not_ge]

private theorem shifted_cut {m : ℕ} (hm : 3 ≤ m) [NeZero (m+m)] {t : ℝ}
    (ht : t ∈ scanPhases (polygonAngle (m+m))) :
    ∃ k : ℕ, ∀ i : Fin (m+m),
      circleCut (polygonAngle (m+m)) t (cyclicShift (m+m) k i) =
        if i.val < m then 1 else -1 := by
  obtain ⟨k, hl, hu⟩ := centered_phase hm ht
  refine ⟨k, fun i => ?_⟩
  simpa only [circleCut, cutSign, cos_shift] using canonical_cut hm hl hu i

private theorem root_half_power {m : ℕ} (hm : 0 < m) :
    polygonRoot (m+m)^m = -1 := by
  rw [polygonRoot, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, step_mul_half hm, Complex.exp_mul_I]
  simp

theorem polygon_unweighted_cut_sum {m : ℕ} (hm : 3 ≤ m) {t : ℝ}
    (ht : t ∈ scanPhases (polygonAngle (m+m))) :
    ∑ i, circleCut (polygonAngle (m+m)) t i = 0 := by
  have : NeZero (m+m) := ⟨by omega⟩
  obtain ⟨k, hx⟩ := shifted_cut hm ht
  rw [← (cyclicShift (m+m) k).sum_comp (circleCut (polygonAngle (m+m)) t)]
  simp only [hx, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd,
    Fin.isLt, ite_true, show ∀ i : Fin m, ¬m+i.val < m by intro i; omega, ite_false]
  simp

private theorem polygon_weighted_cut_sum {m : ℕ} (hm : 3 ≤ m) {t : ℝ}
    (ht : t ∈ scanPhases (polygonAngle (m+m))) :
    ∃ k : ℕ, (∑ i : Fin (m+m),
      (circleCut (polygonAngle (m+m)) t i : ℂ) * polygonRoot (m+m)^i.val) =
      polygonRoot (m+m)^k * (2 * ∑ i : Fin m, polygonRoot (m+m)^i.val) := by
  have : NeZero (m+m) := ⟨by omega⟩
  obtain ⟨k, hx⟩ := shifted_cut hm ht
  refine ⟨k, ?_⟩
  let z := polygonRoot (m+m)
  rw [← (cyclicShift (m+m) k).sum_comp
    (fun i => (circleCut (polygonAngle (m+m)) t i : ℂ)*z^i.val)]
  change (∑ i : Fin (m+m), (circleCut (polygonAngle (m+m)) t (cyclicShift (m+m) k i) : ℂ) *
    polygonRoot (m+m)^(cyclicShift (m+m) k i).val) = _
  simp only [hx, root_shift, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd, Fin.isLt, ite_true,
    show ∀ i : Fin m, ¬m+i.val < m by intro i; omega, ite_false, Complex.ofReal_one,
    Complex.ofReal_neg, one_mul, neg_one_mul]
  simp_rw [pow_add, root_half_power (by omega : 0 < m)]
  simp only [neg_one_mul, mul_neg, neg_neg, ← mul_sum]
  ring

private theorem polygonRoot_norm (n : ℕ) : ‖polygonRoot n‖ = 1 := by
  simp [polygonRoot, Complex.norm_exp, Complex.mul_re]

private theorem root_chord_length {n : ℕ} (hn : 1 < n) :
    ‖polygonRoot n-1‖ = 2*sin (π/n) := by
  let θ : ℝ := π/n
  let d := polygonStep n
  have hθp : 0 < θ := by dsimp [θ]; positivity
  have hθl : θ < π := by
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    exact (div_lt_iff₀ (by positivity : (0:ℝ)<n)).2 (by nlinarith [pi_pos])
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθp hθl
  have hcos : cos d = 1-2*sin θ^2 := by
    have he : d = θ+θ := by dsimp [d, θ, polygonStep]; ring
    rw [he, cos_add]
    nlinarith only [sin_sq_add_cos_sq θ]
  have hr : (polygonRoot n).re = cos d := by
    change (Complex.exp ((d:ℂ)*Complex.I)).re = _
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hi : (polygonRoot n).im = sin d := by
    change (Complex.exp ((d:ℂ)*Complex.I)).im = _
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
  have hsq : ‖polygonRoot n-1‖^2 = (2*sin θ)^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, hr, hi, sub_zero]
    calc
      _ = cos d^2+sin d^2-2*cos d+1 := by ring
      _ = _ := by rw [cos_sq_add_sin_sq, hcos]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- The norm of the signed sum in the polygon example, including its independence
from the chosen nonboundary phase. -/
theorem polygon_cut_norm {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : t ∈ scanPhases (polygonAngle (m+m))) :
    ‖∑ i : Fin (m+m), (circleCut (polygonAngle (m+m)) t i : ℂ) *
        polygonRoot (m+m)^i.val‖ = 2/sin (π/((m+m : ℕ):ℝ)) := by
  obtain ⟨k, hk⟩ := polygon_weighted_cut_sum hm ht
  have hn : 1 < m+m := by omega
  have hz := polygonRoot_primitive (n := m+m) (by omega)
  have hne := hz.ne_one hn
  have hg : ∑ i : Fin m, polygonRoot (m+m)^i.val = (-2:ℂ)/(polygonRoot (m+m)-1) := by
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hne, root_half_power (by omega)]
    congr 1
    ring
  rw [hk, hg, norm_mul, norm_pow, polygonRoot_norm, one_pow, one_mul, norm_mul, norm_div,
    root_chord_length hn]
  have hp : 0 < sin (π/((m+m : ℕ):ℝ)) := by
    have hn' : (1:ℝ) < (m+m : ℕ) := by exact_mod_cast hn
    exact sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ (by positivity)).2 (by nlinarith [pi_pos]))
  norm_num
  field_simp

private theorem weighted_normSq {n : ℕ} (x : Fin n → ℝ) :
    ‖∑ i : Fin n, (x i : ℂ) * polygonRoot n ^ i.val‖^2 =
      (∑ i, x i * cos (polygonAngle n i))^2 + (∑ i, x i * sin (polygonAngle n i))^2 := by
  have hroot (i : Fin n) : polygonRoot n^i.val =
      (cos (polygonAngle n i) : ℝ) + (sin (polygonAngle n i) : ℝ)*Complex.I := by
    rw [polygonRoot, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rfl
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [hroot, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, sub_zero, add_zero, zero_add, mul_one, pow_two]

private theorem binaryValue_smul {n : ℕ} (a : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    binaryValue (a • Q) x = a * binaryValue Q x := by
  unfold binaryValue
  rw [pairing_comm (a • Q), pairing_smul_right, pairing_comm (vecMulVec x x) Q]

private theorem polygon_cost_binary_formula {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    binaryValue (frameCost a (polygonFactor n)) x =
      (a/n)*(∑ i, x i)^2 + (2/(n:ℝ))*‖∑ i : Fin n, (x i : ℂ)*polygonRoot n ^ i.val‖^2 := by
  have h₁ : binaryValue (allOnes : Matrix (Fin n) (Fin n) ℝ) x = (∑ i, x i)^2 := by
    simp only [binaryValue, pairing, allOnes_apply, one_mul, vecMulVec_apply, ← mul_sum, ← sum_mul, pow_two]
  have h₂ : binaryValue (gram (polygonFactor n)) x =
      (∑ i, x i * cos (polygonAngle n i))^2 + (∑ i, x i * sin (polygonAngle n i))^2 := by
    simp only [binaryValue, pairing, gram_apply, Fin.sum_univ_two, polygonFactor_zero,
      polygonFactor_one, vecMulVec_apply, add_mul, sum_add_distrib, pow_two]
    congr 1 <;> simp only [sum_mul, mul_sum]
    all_goals
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
  change pairing (a • meanProjector + frameProjector (polygonFactor n)) (vecMulVec x x) = _
  rw [pairing_add_left]
  change binaryValue (a • meanProjector) x + binaryValue (frameProjector (polygonFactor n)) x = _
  simp only [meanProjector, frameProjector, smul_smul, binaryValue_smul, h₁, h₂,
    weighted_normSq, Fintype.card_fin, Nat.cast_ofNat]
  ring

/-- All nonboundary cuts have the value stated in the proof of Theorem 5.1. -/
theorem polygon_cut_value {m : ℕ} (hm : 3 ≤ m) (a : ℝ) {t : ℝ}
    (ht : t ∈ scanPhases (polygonAngle (m+m))) :
    binaryValue (frameCost a (polygonFactor (m+m))) (circleCut (polygonAngle (m+m)) t) =
      8/(((m+m : ℕ):ℝ)*sin (π/((m+m : ℕ):ℝ))^2) := by
  rw [polygon_cost_binary_formula, polygon_unweighted_cut_sum hm ht, polygon_cut_norm hm ht]
  ring

theorem polygon_cut_ratio {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha : 1 < a) {t : ℝ}
    (ht : t ∈ scanPhases (polygonAngle (m+m))) :
    binaryValue (frameCost a (polygonFactor (m+m))) (circleCut (polygonAngle (m+m)) t) /
      opt (frameCost a (polygonFactor (m+m))) =
      8/(a*((m+m : ℕ):ℝ)^2*sin (π/((m+m : ℕ):ℝ))^2) := by
  have : Nonempty (Fin (m+m)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨ho, _, _⟩ := frameCost_optima (polygon_moments (n := m+m) (by omega)).1 ha
  rw [polygon_cut_value hm a ht, ho, Fintype.card_fin]
  ring

theorem polygon_ratio_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m : ℕ => 8/(a*((m+m : ℕ):ℝ)^2*sin (π/((m+m : ℕ):ℝ))^2))
      atTop (𝓝 (8/(a*π^2))) := by
  let x := fun m : ℕ => π/((m+m : ℕ):ℝ)
  have he (m : ℕ) : x m = (π/2)/(m:ℝ) := by
    change π/((m+m : ℕ):ℝ) = _
    rw [div_div, Nat.cast_add, two_mul]
  have hx : Tendsto x atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [show x = _ from funext he]
      exact tendsto_const_div_atTop_nhds_zero_nat (π/2 : ℝ)
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
      have hn : (0:ℝ) < (m+m : ℕ) := by exact_mod_cast (show 0 < m+m by omega)
      exact (div_pos pi_pos hn).ne'
  have h := Real.tendsto_sin_div_nhdsNE_zero.comp hx
  have hsin : Tendsto (fun m : ℕ => ((m+m : ℕ):ℝ)*sin (x m)) atTop (𝓝 π) := by
    have hp : Tendsto (fun _ : ℕ => π) atTop (𝓝 π) := tendsto_const_nhds
    have h' : Tendsto (fun m : ℕ => π * (sin (x m) / x m)) atTop (𝓝 π) := by
      simpa only [mul_one, Function.comp_def] using
        hp.mul h
    apply h'.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    have hn : (0:ℝ) < (m+m : ℕ) := by exact_mod_cast (show 0 < m+m by omega)
    dsimp only [x]
    field_simp
  have ha' : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  have hn : Tendsto (fun _ : ℕ => (8:ℝ)) atTop (𝓝 8) := tendsto_const_nhds
  have hlim := hn.div (ha'.mul (hsin.pow 2)) (by positivity)
  convert hlim using 1
  funext m
  change 8/(a*((m+m : ℕ):ℝ)^2*sin (x m)^2) =
    8/(a*(((m+m : ℕ):ℝ)*sin (x m))^2)
  rw [mul_pow, mul_assoc]

/-- A larger uniform factor than 4/π² fails for the specified scan started
at a genuine strict local maximum modulo orthogonal symmetry. -/
theorem width_two_scan_sharp {c : ℝ} (hc : 4/π^2 < c) :
    ∃ (m : ℕ) (a : ℝ), 3 ≤ m ∧ 1 < a ∧ a < 2 ∧
      (frameCost a (polygonFactor (m+m))).PosSemidef ∧
      (frameCost a (polygonFactor (m+m))).rank = 3 ∧
      StrictLocalMaxModulo (frameCost a (polygonFactor (m+m))) (polygonFactor (m+m)) ∧
      ∀ t ∈ scanPhases (polygonAngle (m+m)),
        binaryValue (frameCost a (polygonFactor (m+m))) (circleCut (polygonAngle (m+m)) t) /
          opt (frameCost a (polygonFactor (m+m))) < c := by
  have hcp : 0 < c := (by positivity : 0 < 4/π^2).trans hc
  have hπ : 0 < π^2 := by positivity
  have hα : 8/(c*π^2) < 2 := by
    apply (div_lt_iff₀ (mul_pos hcp hπ)).2
    have h := (div_lt_iff₀ hπ).mp hc
    nlinarith only [h]
  obtain ⟨a, ha, ha2⟩ := exists_between (max_lt (show (1:ℝ)<2 by norm_num) hα)
  have ha1 : 1 < a := (le_max_left _ _).trans_lt ha
  have ha0 : 0 < a := one_pos.trans ha1
  have hlim : 8/(a*π^2) < c := by
    apply (div_lt_iff₀ (mul_pos ha0 hπ)).2
    have h : 8/(c*π^2) < a := (le_max_right _ _).trans_lt ha
    have hh := (div_lt_iff₀ (mul_pos hcp hπ)).mp h
    nlinarith only [hh]
  have hev := (polygon_ratio_tendsto ha0).eventually (Iio_mem_nhds hlim)
  obtain ⟨m, hr, hm⟩ := (hev.and (eventually_ge_atTop (3:ℕ))).exists
  have : Nonempty (Fin (m+m)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hY, h3, h4⟩ := polygon_moments (n := m+m) (by omega)
  have hc' : a < (Fintype.card (Fin 2) : ℝ)/((Fintype.card (Fin 2) : ℝ)-1) := by
    norm_num
    exact ha2
  have hl := (frame_strict_local_maximum hY h3 h4 (by simp) ha1 hc').1
  refine ⟨m,a,hm,ha1,ha2,frameCost_psd ha0.le _,?_,hl,?_⟩
  · simpa using frameCost_rank hY ha0
  · intro t ht
    rwa [polygon_cut_ratio hm ha1 ht]

end
end SharpPSD
