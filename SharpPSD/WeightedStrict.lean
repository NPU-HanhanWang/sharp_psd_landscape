module

public import SharpPSD.WeightedDecomposition
public import SharpPSD.LocalMaximum

/-! Section 4.2. Strictness using only the first three moments and quadratic spanning. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {d : ι → ℝ} {Y V : Matrix ι κ ℝ}

/-- Dual form of (span). A quadratic form vanishes on the rows only if its
symmetric part vanishes. This is exactly the tangent test for Y*A. -/
def QuadraticSpan (Y : Matrix ι κ ℝ) : Prop :=
  ∀ A : Matrix κ κ ℝ, Tangent Y (Y * A) → Aᵀ = -A

theorem WeightedMoments.of_unit (h : CenteredTight Y) (h3 : ThirdMoment Y) :
    WeightedMoments (fun _ => 1) Y :=
  ⟨fun _ => one_pos, h.feasible, by simpa using h.centered, by simpa using h.tight,
    by simpa [ThirdMoment] using h3⟩

variable [Nonempty ι] [Nonempty κ]

theorem weighted_negative_transverse (h : WeightedMoments d Y) (hk : 2 ≤ Fintype.card κ)
    (hspan : QuadraticSpan Y) {a : ℝ} (ha : 0 ≤ a)
    (hc : a < (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1))
    (hne : V ≠ 0) (ht : Tangent Y V) (hn : RotationNormal Y V) :
    hessianForm (weightedCost d a Y) Y V < 0 := by
  have hk2 : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < Fintype.card κ := by linarith
  have hk1 : (0 : ℝ) < (Fintype.card κ : ℝ) - 1 := by linarith
  have hneg : a * (1 - 1 / (Fintype.card κ : ℝ)) - 1 < 0 := by
    rw [lt_div_iff₀ hk1] at hc
    field_simp
    linarith
  obtain ⟨⟨b,W⟩, ⟨hv, hW, hm⟩, _⟩ := weighted_decomposition h hk ht
  change V = constantMode Y b + W at hv
  by_contra! hnonneg
  rw [hv] at hnonneg
  have he := weighted_hessian_split h ha b hW hm
  have hC := weightedNormSq_nonneg h.positive (constantMode Y b)
  have hR := weightedNormSq_nonneg h.positive ((1 - weightedProjector d Y) * W)
  have hcu := mul_nonpos_of_nonpos_of_nonneg hneg.le hC
  have hzero : constantMode Y b = 0 := by
    apply (weightedNormSq_zero h.positive).mp
    by_contra hne'
    have hneg' := mul_neg_of_neg_of_pos hneg (lt_of_le_of_ne hC (Ne.symm hne'))
    linarith only [hnonneg, he, hneg', hR]
  have hzero' : (1 - weightedProjector d Y) * W = 0 := by
    apply (weightedNormSq_zero h.positive).mp
    linarith only [hnonneg, he, hcu, hR]
  rw [hzero, zero_add] at hv
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, weightedProjector, gram, Matrix.smul_mul,
    Matrix.mul_assoc Y _ (diagonal d), Matrix.mul_assoc, ← Matrix.mul_smul] at hzero'
  let A := ((Fintype.card κ : ℝ) / ∑ i, d i) • (Yᵀ * diagonal d * W)
  have hVA : V = Y * A := hv.trans hzero'
  have hsk := hspan A (hVA ▸ ht)
  have horth := hn A hsk
  rw [← hVA] at horth
  exact hne ((pairing_self_eq_zero V).mp horth)

/-- A strengthened Theorem 4.2(i), also allowing arbitrary positive weights. -/
theorem weighted_strict (h : WeightedMoments d Y) (hk : 2 ≤ Fintype.card κ)
    (hspan : QuadraticSpan Y) {a : ℝ} (ha : 1 < a)
    (hc : a < (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) :
    let Q := weightedCost d a Y
    StrictLocalMaxModulo Q Y ∧ objective Q Y < sdp Q ∧
      objective Q Y / sdp Q = 1 / a ∧ objective Q Y / opt Q = 1 / a := by
  have ha0 : 0 ≤ a := by linarith
  have hlocal := strict_of_negative_transverse (weightedCost_psd h ha0).isHermitian h.feasible
    (weightedCost_stationary h a) (fun _ => weighted_negative_transverse h hk hspan ha0 hc)
  obtain ⟨ho, hs, _⟩ := weightedCost_optima h ha
  have ht := h.mass
  refine ⟨hlocal, ?_, ?_, ?_⟩
  · rw [weightedCost_value h, hs]
    simpa using mul_lt_mul_of_pos_right ha ht
  · rw [weightedCost_value h, hs]
    field_simp
  · rw [weightedCost_value h, ho]
    field_simp

theorem frame_strict_of_span (h : CenteredTight Y) (h3 : ThirdMoment Y)
    (hk : 2 ≤ Fintype.card κ) (hspan : QuadraticSpan Y) {a : ℝ} (ha : 1 < a)
    (hc : a < (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) :
    StrictLocalMaxModulo (frameCost a Y) Y ∧ objective (frameCost a Y) Y < sdp (frameCost a Y) ∧
      objective (frameCost a Y) Y / sdp (frameCost a Y) = 1 / a ∧
      objective (frameCost a Y) Y / opt (frameCost a Y) = 1 / a := by
  simpa only [weightedCost_one] using
    weighted_strict (WeightedMoments.of_unit h h3) hk hspan ha hc

omit [Nonempty κ] in
theorem frame_negative_direction (h : CenteredTight Y) (hk : 2 ≤ Fintype.card κ)
    (a : ℝ) (hn : (Fintype.card κ : ℝ) + a < Fintype.card ι) :
    ∃ V, Tangent Y V ∧ hessianForm (frameCost a Y) Y V < 0 := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  let Q := frameCost a Y
  by_contra! hw
  have hm : multiplier (-Q) Y = -multiplier Q Y := by
    ext i
    simp [multiplier]
  have hs : slack (-Q) Y = -slack Q Y := by
    ext i j
    simp [slack, hm, diagonal_apply]
    split_ifs <;> ring
  have hc : ConcaveAt (-Q) Y 0 := by
    intro V hV
    have hp : pairing (-slack Q Y) (gram V) = - pairing (slack Q Y) (gram V) := by
      simp [pairing]
    have he := hw V hV
    rw [hessianForm, hs, hp, zero_mul]
    change 0 ≤ -2 * pairing (slack Q Y) (gram V) at he
    linarith
  let i : ι := Classical.choice ‹Nonempty ι›
  have hi := multiplier_ge_diag h.feasible hk hc i
  rw [hm, Matrix.neg_apply, Pi.neg_apply, frameCost_multiplier h, neg_le_neg_iff] at hi
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hii : Q i i = ((Fintype.card κ : ℝ) + a) / Fintype.card ι := by
    simp only [Q, frameCost, Matrix.add_apply, Matrix.smul_apply, meanProjector, frameProjector,
      smul_eq_mul, allOnes_apply, h.feasible i]
    ring
  rw [hii, le_div_iff₀ hn0] at hi
  linarith


theorem frame_curvature_at (h : CenteredTight Y) (h3 : ThirdMoment Y)
    (hk : 2 ≤ Fintype.card κ) {τ : ℝ} (hτ : 0 ≤ τ) :
    let k : ℝ := Fintype.card κ
    let a := k / (k - 1) * (1 + τ / 2)
    let Q := frameCost a Y
    1 < a ∧ Q.PosSemidef ∧ Q.rank = Fintype.card κ + 1 ∧ Stationary Q Y ∧
    ConcaveAt Q Y τ ∧ (∃ C, Tangent Y C ∧ C ≠ 0 ∧ hessianAction Q Y C = τ • C) ∧
    objective Q Y = ((k - 1) / k) * sdp Q - Fintype.card ι * τ / 2 := by
  let k : ℝ := Fintype.card κ
  let a := k / (k - 1) * (1 + τ / 2)
  have hk2 : 2 ≤ k := by change (2:ℝ) ≤ Fintype.card κ; exact_mod_cast hk
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have ha : 1 < a := by
    change 1 < k / (k - 1) * (1 + τ / 2)
    rw [div_mul_eq_mul_div, lt_div_iff₀ hk1]
    nlinarith
  have he : a * (1 - 1 / k) - 1 = τ / 2 := by
    dsimp [a]
    field_simp
    ring
  have hm := frame_max_curvature h h3 hk (a := a) (by rw [he]; linarith)
  dsimp only at hm
  rw [he, show 2 * (τ / 2) = τ by ring] at hm
  have ha0 : 0 < a := by linarith
  refine ⟨ha, frameCost_psd ha0.le Y, frameCost_rank h ha0, frameCost_stationary h a,
    hm.1, hm.2, ?_⟩
  rw [frameCost_value h, (frameCost_optima h ha).2.1]
  change (Fintype.card ι : ℝ) = (k-1)/k * (a * Fintype.card ι) - _
  dsimp [a]
  field_simp
  ring

/-- A correlation matrix proportional to the complementary projector realizes zero cost. -/
theorem frame_lower_sdp (h : CenteredTight Y) (h3 : ThirdMoment Y)
    (hn : Fintype.card κ + 1 < Fintype.card ι) {a : ℝ} (ha : 0 ≤ a) :
    sdp (-frameCost a Y) = 0 := by
  let n : ℝ := Fintype.card ι
  let k : ℝ := Fintype.card κ
  have hn0 : 0 < n := by change (0:ℝ) < Fintype.card ι; exact_mod_cast Fintype.card_pos
  have hn1 : k + 1 < n := by change (Fintype.card κ : ℝ) + 1 < Fintype.card ι; exact_mod_cast hn
  have ht : 0 < 1 - (k + 1) / n := by rw [sub_pos, div_lt_iff₀ hn0]; linarith
  let R := (1 : Matrix ι ι ℝ) - meanProjector - frameProjector Y
  let X := (1 - (k + 1) / n)⁻¹ • R
  have hX : X ∈ elliptope := by
    refine ⟨(frameComplement_psd h).smul (inv_nonneg.mpr ht.le), ?_⟩
    intro i
    have hr : R i i = 1 - (k + 1) / n := by
      simp only [R, Matrix.sub_apply, Matrix.one_apply_eq, meanProjector, frameProjector,
        Matrix.smul_apply, smul_eq_mul, allOnes_apply, h.feasible i]
      dsimp [n,k]
      ring
    exact (congrArg ((1 - (k+1)/n)⁻¹ * ·) hr).trans (inv_mul_cancel₀ ht.ne')
  have hw := WeightedMoments.of_unit h h3
  have h1 : (meanProjector : Matrix ι ι ℝ) * meanProjector = meanProjector := by
    simpa [weightedMean, meanProjector] using weightedMean_idem hw
  have h2 : frameProjector Y * frameProjector Y = frameProjector Y := by
    simpa [weightedProjector, frameProjector] using weightedProjector_idem hw
  have h3' : meanProjector * frameProjector Y = 0 ∧ frameProjector Y * meanProjector = 0 := by
    simpa [weightedMean, weightedProjector, meanProjector, frameProjector]
      using weightedProjectors_orthogonal hw
  have hQX : frameCost a Y * X = 0 := by
    simp only [frameCost, X, R, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.mul_one, h1, h2, h3'.1, h3'.2, add_sub_cancel_left, zero_add, sub_self, smul_zero, add_zero]
  have hnq (B : Matrix ι ι ℝ) : pairing (-frameCost a Y) B = -pairing (frameCost a Y) B := by
    simp [pairing]
  have hz : pairing (-frameCost a Y) X = 0 := by
    rw [hnq, neg_eq_zero]
    have hXsym (i j : ι) : X i j = X j i := by simpa using hX.1.isHermitian.apply j i
    calc
      _ = ∑ i, (frameCost a Y * X) i i := by
        simp only [pairing, Matrix.mul_apply]
        apply sum_congr rfl
        intro i _
        exact sum_congr rfl (fun j _ => by rw [hXsym i j])
      _ = 0 := by simp [hQX]
  refine (sdp_eq_of_upper hX ?_).trans hz
  intro Z hZ
  rw [hz, hnq]
  exact neg_nonpos.mpr (pairing_nonneg (frameCost_psd ha Y) hZ.1)

end
end SharpPSD
