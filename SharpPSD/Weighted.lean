module

public import SharpPSD.Sharpness
public import SharpPSD.Certificate

/-! Section 4.1. Weighted frames and their exact SDP solution.
Real matrices use the row convention. The weighted orthogonal projections act on the left. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The three moment identities (moments), without dividing by the total mass. -/
structure WeightedMoments (d : ι → ℝ) (Y : Matrix ι κ ℝ) : Prop where
  positive : ∀ i, 0 < d i
  feasible : Feasible Y
  centered : ∀ j, ∑ i, d i * Y i j = 0
  tight : Yᵀ * diagonal d * Y = ((∑ i, d i) / Fintype.card κ) • (1 : Matrix κ κ ℝ)
  third : ∀ a b c, ∑ i, d i * Y i a * Y i b * Y i c = 0

def weightedMean (d : ι → ℝ) : Matrix ι ι ℝ :=
  (1 / ∑ i, d i) • (allOnes * diagonal d)

def weightedProjector (d : ι → ℝ) (Y : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  ((Fintype.card κ : ℝ) / ∑ i, d i) • (gram Y * diagonal d)

def weightedCost (d : ι → ℝ) (a : ℝ) (Y : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  diagonal d * (a • weightedMean d + weightedProjector d Y)

omit [DecidableEq κ] in
theorem weightedCost_apply (d : ι → ℝ) (a : ℝ) (Y : Matrix ι κ ℝ) (i j : ι) :
    weightedCost d a Y i j =
      (a * d i * d j + (Fintype.card κ : ℝ) * d i * gram Y i j * d j) / ∑ l, d l := by
  simp only [weightedCost, diagonal_mul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, weightedMean, weightedProjector, mul_diagonal, allOnes_apply]
  ring

omit [DecidableEq κ] in
theorem weightedCost_one (a : ℝ) (Y : Matrix ι κ ℝ) :
    weightedCost (fun _ => 1) a Y = frameCost a Y := by
  simp [weightedCost, weightedMean, weightedProjector, frameCost, meanProjector, frameProjector]

variable {d : ι → ℝ} {Y : Matrix ι κ ℝ} [Nonempty ι] [Nonempty κ]

omit [Nonempty κ] in
theorem WeightedMoments.mass (h : WeightedMoments d Y) : 0 < ∑ i, d i :=
  sum_pos (fun i _ => h.positive i) univ_nonempty

omit [Nonempty ι] in
theorem weightedMean_apply (d : ι → ℝ) (i j : ι) :
    weightedMean d i j = (1 / ∑ l, d l) * d j := by simp [weightedMean]

omit [Nonempty ι] [Nonempty κ] in
theorem weightedMean_factor (h : WeightedMoments d Y) : weightedMean d * Y = 0 := by
  ext i j
  simp [weightedMean_apply, Matrix.mul_apply, mul_assoc, ← mul_sum, h.centered]

theorem weightedProjector_factor (h : WeightedMoments d Y) : weightedProjector d Y * Y = Y := by
  have hk : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have ht := h.mass
  rw [weightedProjector, gram, Matrix.smul_mul, Matrix.mul_assoc Y _ (diagonal d),
    Matrix.mul_assoc, h.tight, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    show (Fintype.card κ : ℝ) / (∑ i, d i) * ((∑ i, d i) / Fintype.card κ) = 1 by
      field_simp, one_smul]

theorem weightedCost_factor (h : WeightedMoments d Y) (a : ℝ) :
    weightedCost d a Y * Y = diagonal d * Y := by
  rw [weightedCost, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, weightedMean_factor h,
    weightedProjector_factor h, smul_zero, zero_add]

theorem weightedCost_multiplier (h : WeightedMoments d Y) (a : ℝ) :
    multiplier (weightedCost d a Y) Y = d := by
  funext i
  rw [multiplier_eq_rowDot, weightedCost_factor h]
  simp only [diagonal_mul, mul_left_comm (Y i _) (d i), ← mul_sum,
    show ∑ j, Y i j * Y i j = 1 from h.feasible i, mul_one]

theorem weightedCost_stationary (h : WeightedMoments d Y) (a : ℝ) :
    Stationary (weightedCost d a Y) Y := by
  rw [Stationary, slack, weightedCost_multiplier h, Matrix.sub_mul, weightedCost_factor h, sub_self]

theorem weightedCost_value (h : WeightedMoments d Y) (a : ℝ) :
    objective (weightedCost d a Y) Y = ∑ i, d i := by
  rw [← sum_multiplier, weightedCost_multiplier h]

omit [Nonempty κ] in
theorem weightedMean_ones (h : WeightedMoments d Y) :
    weightedMean d * allOnes = allOnes := by
  have ht := h.mass
  ext i j
  simp [weightedMean_apply, Matrix.mul_apply, ← mul_sum, ht.ne']

omit [Nonempty ι] [Nonempty κ] in
theorem weightedProjector_ones (h : WeightedMoments d Y) :
    weightedProjector d Y * allOnes = 0 := by
  have hc : Yᵀ * diagonal d * (allOnes : Matrix ι ι ℝ) = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [mul_comm, h.centered]
  rw [weightedProjector, gram, Matrix.smul_mul, Matrix.mul_assoc Y _ (diagonal d),
    Matrix.mul_assoc, hc, Matrix.mul_zero, smul_zero]

omit [Nonempty κ] in
theorem weightedMean_idem (h : WeightedMoments d Y) :
    weightedMean d * weightedMean d = weightedMean d := by
  conv_lhs => arg 2; unfold weightedMean
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, weightedMean_ones h]
  rfl

theorem weightedProjector_idem (h : WeightedMoments d Y) :
    weightedProjector d Y * weightedProjector d Y = weightedProjector d Y := by
  conv_lhs => arg 2; unfold weightedProjector gram
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, weightedProjector_factor h]
  rfl

omit [Nonempty κ] [Nonempty ι] in
theorem weightedProjectors_orthogonal (h : WeightedMoments d Y) :
    weightedMean d * weightedProjector d Y = 0 ∧ weightedProjector d Y * weightedMean d = 0 := by
  constructor
  · rw [weightedProjector, gram, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      weightedMean_factor h, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
  · rw [weightedMean, Matrix.mul_smul, ← Matrix.mul_assoc, weightedProjector_ones h,
      Matrix.zero_mul, smul_zero]

omit [Nonempty ι] in
theorem weightedMean_adjoint (d : ι → ℝ) :
    (weightedMean d)ᵀ * diagonal d = diagonal d * weightedMean d := by
  ext i j
  simp [weightedMean]
  ring

omit [DecidableEq κ] [Nonempty κ] [Nonempty ι] in
theorem weightedProjector_adjoint (d : ι → ℝ) (Y : Matrix ι κ ℝ) :
    (weightedProjector d Y)ᵀ * diagonal d = diagonal d * weightedProjector d Y := by
  ext i j
  have hg : gram Y j i = gram Y i j := by simp [mul_comm]
  simp only [diagonal_mul, mul_diagonal, transpose_apply, weightedProjector,
    Matrix.smul_apply, smul_eq_mul, hg]
  ring


omit [Nonempty κ] [Nonempty ι] in
private theorem weighted_projection_psd {P : Matrix ι ι ℝ} (hd : ∀ i, 0 < d i)
    (he : Pᵀ * diagonal d = diagonal d * P) (hi : P * P = P) :
    (diagonal d * P).PosSemidef := by
  have hD : (diagonal d).PosSemidef := PosSemidef.diagonal (fun i => (hd i).le)
  simpa only [conjTranspose_eq_transpose_of_trivial, he, Matrix.mul_assoc, hi]
    using hD.conjTranspose_mul_mul_same P

theorem weightedCost_psd (h : WeightedMoments d Y) {a : ℝ} (ha : 0 ≤ a) :
    (weightedCost d a Y).PosSemidef := by
  rw [weightedCost, Matrix.mul_add, Matrix.mul_smul]
  exact ((weighted_projection_psd h.positive (weightedMean_adjoint d)
    (weightedMean_idem h)).smul ha).add
    (weighted_projection_psd h.positive (weightedProjector_adjoint d Y) (weightedProjector_idem h))

/-- The independent columns of the augmented frame witness rank exactly k+1. -/
theorem weightedCost_rank (h : WeightedMoments d Y) {a : ℝ} (ha : 0 < a) :
    (weightedCost d a Y).rank = Fintype.card κ + 1 := by
  let T : ℝ := ∑ i, d i
  let k : ℝ := Fintype.card κ
  have ht : 0 < T := h.mass
  have hk : 0 < k := by change (0:ℝ) < Fintype.card κ; exact_mod_cast Fintype.card_pos
  let c := Real.sqrt (a / T)
  let s := Real.sqrt (k / T)
  have hc : 0 < c := Real.sqrt_pos.2 (div_pos ha ht)
  have hs : 0 < s := Real.sqrt_pos.2 (div_pos hk ht)
  let W : Matrix ι (Unit ⊕ κ) ℝ := of fun i b => b.elim (fun _ => c) (fun j => s * Y i j)
  have hgram : weightedCost d a Y = diagonal d * gram W * diagonal d := by
    ext i j
    rw [weightedCost_apply, mul_diagonal, diagonal_mul]
    simp only [gram_apply, W, of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_unique]
    have hc2 : c * c = a / T := Real.mul_self_sqrt (by positivity)
    have hs2 : s * s = k / T := Real.mul_self_sqrt (by positivity)
    simp_rw [show ∀ b, s * Y i b * (s * Y j b) = (s * s) * (Y i b * Y j b) by
      intro b; ring, ← mul_sum, hc2, hs2]
    change (a * d i * d j + k * d i * _ * d j) / T = _
    ring
  have hker (z : Unit ⊕ κ → ℝ) (hz : W *ᵥ z = 0) : z = 0 := by
    let v : κ → ℝ := z ∘ Sum.inr
    have hw (i : ι) : (W *ᵥ z) i = c * z (.inl ()) + s * (Y *ᵥ v) i := by
      simp only [mulVec, dotProduct, W, of_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        Sum.elim_inl, Sum.elim_inr, v, Function.comp_apply, mul_assoc, mul_sum]
    have hv : ∑ i, d i * (Y *ᵥ v) i = 0 := by
      simp only [mulVec, dotProduct, mul_sum, ← mul_assoc]
      rw [sum_comm]
      simp [← sum_mul, h.centered]
    have hsum : ∑ i, d i * (W *ᵥ z) i = 0 := by simp [hz]
    simp only [hw, mul_add, sum_add_distrib, mul_left_comm (d _) s,
      ← mul_sum, hv, mul_zero, add_zero, ← sum_mul] at hsum
    change T * (c * z (.inl ())) = 0 at hsum
    have hleft : z (.inl ()) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left ht.ne')).resolve_left hc.ne'
    have hYv : Y *ᵥ v = 0 := by
      funext i
      have he := congrFun hz i
      rw [hw, hleft, mul_zero, zero_add] at he
      exact (mul_eq_zero.mp he).resolve_left hs.ne'
    have hc' := congrArg ((Yᵀ * diagonal d) *ᵥ ·) hYv
    rw [mulVec_mulVec, h.tight, smul_mulVec, one_mulVec, mulVec_zero] at hc'
    have hright (j : κ) : z (.inr j) = 0 := by
      have hh : (T / k) * z (.inr j) = 0 := congrFun hc' j
      exact (mul_eq_zero.mp hh).resolve_left (div_pos ht hk).ne'
    funext b
    cases b with
    | inl u => cases u; exact hleft
    | inr j => exact hright j
  have hinj : Function.Injective W.mulVec := by
    intro u v huv
    exact sub_eq_zero.mp (hker (u - v) (by simp [mulVec_sub, huv]))
  have hD : IsUnit (diagonal d).det := by
    rw [det_diagonal, isUnit_iff_ne_zero]
    exact (prod_pos (fun i _ => h.positive i)).ne'
  rw [hgram, rank_mul_eq_left_of_isUnit_det _ _ hD, rank_mul_eq_right_of_isUnit_det _ _ hD,
    gram, Matrix.rank_self_mul_transpose, Matrix.rank,
    LinearMap.finrank_range_of_inj (f := W.mulVecLin) hinj, Module.finrank_fintype_fun_eq_card]
  simp [Fintype.card_sum, Nat.add_comm]

omit [Nonempty κ] in
theorem weightedMean_complement_psd (h : WeightedMoments d Y) :
    (diagonal d * (1 - weightedMean d)).PosSemidef := by
  apply weighted_projection_psd h.positive
  · simp only [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.one_mul, weightedMean_adjoint]
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, weightedMean_idem h,
      sub_self, sub_zero]

theorem weighted_complement_psd (h : WeightedMoments d Y) :
    (diagonal d * (1 - weightedMean d - weightedProjector d Y)).PosSemidef := by
  apply weighted_projection_psd h.positive
  · simp only [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.one_mul, weightedMean_adjoint, weightedProjector_adjoint]
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      weightedMean_idem h, weightedProjector_idem h, (weightedProjectors_orthogonal h).1,
      (weightedProjectors_orthogonal h).2]
    abel

omit [Nonempty κ] in
theorem weightedCost_ones (h : WeightedMoments d Y) (a : ℝ) :
    weightedCost d a Y *ᵥ (fun _ => 1) = a • d := by
  have hv : weightedCost d a Y * allOnes = a • (diagonal d * allOnes) := by
    rw [weightedCost, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, weightedMean_ones h,
      weightedProjector_ones h, add_zero, Matrix.mul_smul]
  funext i
  have he := congrFun (congrFun hv i) i
  rw [Matrix.mul_apply, Matrix.smul_apply, diagonal_mul] at he
  simpa [mulVec, dotProduct] using he


omit [Nonempty ι] [Nonempty κ] [DecidableEq κ] in
private theorem weightedCost_upper {X : Matrix ι ι ℝ} (d : ι → ℝ) (Y : Matrix ι κ ℝ)
    (a : ℝ) (hX : X ∈ elliptope) :
    (a - 1) * pairing (diagonal d * (1 - weightedMean d)) X +
      pairing (diagonal d * (1 - weightedMean d - weightedProjector d Y)) X =
      a * (∑ i, d i) - pairing (weightedCost d a Y) X := by
  have h1 : pairing (diagonal d) X = ∑ i, d i := by
    rw [pairing_diagonal]
    simp [hX.2]
  simp only [weightedCost, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
    pairing_add_left, pairing_scale, pairing_sub_left, h1]
  ring

/-- The sign and SDP optima agree. The unique SDP optimizer is the rank-one all-ones matrix. -/
theorem weightedCost_optima (h : WeightedMoments d Y) {a : ℝ} (ha : 1 < a) :
    opt (weightedCost d a Y) = a * (∑ i, d i) ∧
      sdp (weightedCost d a Y) = a * (∑ i, d i) ∧
      ∀ X ∈ elliptope, pairing (weightedCost d a Y) X = a * (∑ i, d i) → X = allOnes := by
  let Q := weightedCost d a Y
  have hJ : (allOnes : Matrix ι ι ℝ) ∈ elliptope :=
    binary_mem_elliptope (x := fun _ => 1) (fun _ => Or.inr rfl)
  have hv : pairing Q allOnes = a * ∑ i, d i := by
    change binaryValue (weightedCost d a Y) (fun _ => 1) = _
    rw [binaryValue_eq_quadratic, quadratic, weightedCost_ones h]
    simp [dotProduct, mul_sum]
  have hu (X : Matrix ι ι ℝ) (hX : X ∈ elliptope) : pairing Q X ≤ a * ∑ i, d i := by
    have he := weightedCost_upper d Y a hX
    have hp := pairing_nonneg (weightedMean_complement_psd h) hX.1
    have hf := pairing_nonneg (weighted_complement_psd h) hX.1
    exact sub_nonneg.mp (he ▸ add_nonneg (mul_nonneg (sub_nonneg.mpr ha.le) hp) hf)
  have hS : sdp Q = a * ∑ i, d i :=
    (sdp_eq_of_upper hJ (fun X hX => (hu X hX).trans_eq hv.symm)).trans hv
  refine ⟨le_antisymm ((opt_le_sdp Q).trans_eq hS) ?_, hS, ?_⟩
  · rw [← hv]
    apply le_csSup
    · exact ⟨sdp Q, fun _ ⟨x, hx, he⟩ => he ▸ pairing_le_sdp Q (binary_mem_elliptope hx)⟩
    · exact ⟨fun _ => 1, fun _ => Or.inr rfl, rfl⟩
  · intro X hX hvX
    have he := weightedCost_upper d Y a hX
    rw [hvX, sub_self] at he
    have hp := pairing_nonneg (weightedMean_complement_psd h) hX.1
    have hf := pairing_nonneg (weighted_complement_psd h) hX.1
    have hz : pairing (diagonal d * (1 - weightedMean d)) X = 0 := by nlinarith
    have hkill : diagonal d * (1 - weightedMean d) * X = 0 := by
      obtain ⟨U, rfl⟩ := psd_has_gram hX.1
      rw [gram, ← Matrix.mul_assoc, psd_kill_gram (weightedMean_complement_psd h) hz,
        Matrix.zero_mul]
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul] at hkill
    have hMX (i j : ι) : X i j = (weightedMean d * X) i j := by
      have hij := congrFun (congrFun hkill i) j
      rw [diagonal_mul, Matrix.zero_apply, Matrix.sub_apply] at hij
      exact sub_eq_zero.mp ((mul_eq_zero.mp hij).resolve_left (h.positive i).ne')
    ext i j
    calc
      X i j = (weightedMean d * X) i j := hMX i j
      _ = (weightedMean d * X) j j := by simp only [Matrix.mul_apply, weightedMean_apply]
      _ = allOnes i j := by rw [← hMX, hX.2, allOnes_apply]

end
end SharpPSD
