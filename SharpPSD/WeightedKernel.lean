module

public import SharpPSD.Weighted

/-! The ranges of the two weighted projections and the dual slack kernel in §4.1. -/

@[expose] public section
open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ] {d : ι → ℝ} {Y : Matrix ι κ ℝ}

omit [Nonempty κ] in
theorem weightedMean_const (h : WeightedMoments d Y) (c : ℝ) :
    weightedMean d *ᵥ (fun _ => c) = fun _ => c := by
  funext i
  simp only [mulVec, dotProduct, weightedMean_apply, ← sum_mul, ← mul_sum,
    one_div, inv_mul_cancel₀ h.mass.ne', one_mul]

omit [Nonempty κ] in
theorem weightedMean_range (h : WeightedMoments d Y) (x : ι → ℝ) :
    x ∈ LinearMap.range (weightedMean d).mulVecLin ↔ ∃ c : ℝ, x = fun _ => c := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(1 / ∑ i, d i) * ∑ i, d i * y i, ?_⟩
    funext i
    change (weightedMean d *ᵥ y) i = _
    simp only [mulVec, dotProduct, weightedMean_apply, mul_assoc, ← mul_sum]
  · rintro ⟨c, rfl⟩
    exact ⟨fun _ => c, weightedMean_const h c⟩

theorem weightedProjector_range (h : WeightedMoments d Y) :
    LinearMap.range (weightedProjector d Y).mulVecLin = LinearMap.range Y.mulVecLin := by
  apply le_antisymm
  · rw [weightedProjector, gram, Matrix.mul_assoc, ← Matrix.mul_smul, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rintro x ⟨v,rfl⟩
    refine ⟨Y *ᵥ v, ?_⟩
    change weightedProjector d Y *ᵥ (Y *ᵥ v) = Y *ᵥ v
    rw [mulVec_mulVec, weightedProjector_factor h]

theorem weighted_dual_psd (h : WeightedMoments d Y) {a : ℝ} (ha : 1 ≤ a) :
    (a • diagonal d - weightedCost d a Y).PosSemidef := by
  have he : a • diagonal d - weightedCost d a Y =
      (a - 1) • (diagonal d * (1 - weightedMean d)) +
        diagonal d * (1 - weightedMean d - weightedProjector d Y) := by
    simp only [weightedCost, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      sub_smul, smul_sub, one_smul]
    abel
  rw [he]
  exact ((weightedMean_complement_psd h).smul (sub_nonneg.mpr ha)).add (weighted_complement_psd h)

theorem weighted_dual_kernel (h : WeightedMoments d Y) {a : ℝ} (ha : 1 < a)
    (x : ι → ℝ) :
    (a • diagonal d - weightedCost d a Y) *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ => c := by
  let P := weightedMean d
  let R := weightedProjector d Y
  let D := diagonal d
  have hinj : Function.Injective D.mulVec := by
    apply Matrix.mulVec_injective_of_isUnit
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, show D = diagonal d from rfl, det_diagonal]
    exact (prod_pos (fun i _ => h.positive i)).ne'
  have hzero : R * P = 0 := (weightedProjectors_orthogonal h).2
  have he : (a • D - weightedCost d a Y) *ᵥ x = 0 ↔ a • x = a • (P *ᵥ x) + R *ᵥ x := by
    rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.smul_mulVec, weightedCost, ← mulVec_mulVec,
      ← Matrix.mulVec_smul]
    change D *ᵥ (a • x) = D *ᵥ ((a • P + R) *ᵥ x) ↔ _
    rw [hinj.eq_iff, Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [he]
  constructor
  · intro hx
    have hr := congrArg R.mulVec hx
    simp only [mulVec_add, mulVec_smul, mulVec_mulVec, hzero, zero_mulVec, smul_zero, zero_add,
      show R * R = R from weightedProjector_idem h] at hr
    have hr0 : R *ᵥ x = 0 := by
      have hz : (a - 1) • (R *ᵥ x) = 0 := by rw [sub_smul, one_smul, hr, sub_self]
      exact (smul_eq_zero.mp hz).resolve_left (sub_pos.mpr ha).ne'
    rw [hr0, add_zero] at hx
    apply (weightedMean_range h x).mp
    exact ⟨x, (smul_right_injective _ (one_pos.trans ha).ne' hx).symm⟩
  · rintro ⟨c, rfl⟩
    have hp : P *ᵥ (fun _ => c) = (fun _ => c) := weightedMean_const h c
    have hr : R *ᵥ (fun _ => c) = 0 := by
      rw [← hp, mulVec_mulVec, hzero, zero_mulVec]
    rw [hp, hr, add_zero]

end
end SharpPSD
