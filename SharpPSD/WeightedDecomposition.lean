module

public import SharpPSD.Weighted

/-! Weighted Hessian decomposition and the converse in Proposition 4.3. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {d : ι → ℝ} {Y V W : Matrix ι κ ℝ}

def weightedNormSq (d : ι → ℝ) (V : Matrix ι κ ℝ) : ℝ := pairing V (diagonal d * V)

omit [DecidableEq κ] in
theorem weightedNormSq_nonneg (hd : ∀ i, 0 < d i) (V : Matrix ι κ ℝ) :
    0 ≤ weightedNormSq d V := by
  rw [weightedNormSq, pairing_mul_right]
  exact pairing_nonneg (PosSemidef.diagonal (fun i => (hd i).le)) (gram_psd V)

omit [DecidableEq κ] in
theorem weightedNormSq_zero (hd : ∀ i, 0 < d i) :
    weightedNormSq d V = 0 ↔ V = 0 := by
  rw [weightedNormSq, pairing_mul_right]
  constructor
  · intro he
    have hz := psd_kill_gram (PosSemidef.diagonal (fun i => (hd i).le)) he
    ext i j
    have h := congrFun (congrFun hz i) j
    rw [diagonal_mul, Matrix.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (hd i).ne'
  · rintro rfl
    simp [gram, pairing_zero_right]

theorem weighted_columnSum_constantMode (h : WeightedMoments d Y) (b : κ → ℝ) (a : κ) :
    ∑ i, d i * constantMode Y b i a =
      ((∑ i, d i) - (∑ i, d i) / Fintype.card κ) * b a := by
  have hs : ∑ i, d i * ((∑ j, Y i j * b j) * Y i a) =
      ∑ j, ((Yᵀ * diagonal d * Y) a j) * b j := by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [Matrix.mul_apply, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_diagonal, transpose_apply]
    ring
  simp only [constantMode, tangentProject_apply, rowInner, rowConstant, of_apply, mul_sub,
    sum_sub_distrib, ← sum_mul, hs]
  simp [h.tight, Matrix.one_apply, ite_mul, mul_ite, sub_mul]

theorem weightedProjector_constantMode (h : WeightedMoments d Y) (b : κ → ℝ) :
    weightedProjector d Y * constantMode Y b = 0 := by
  have hz : Yᵀ * diagonal d * constantMode Y b = 0 := by
    ext a c
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply, constantMode, tangentProject_apply, rowConstant,
      of_apply, mul_sub, sum_sub_distrib, ← sum_mul, mul_comm (Y _ a) (d _),
      h.centered, zero_mul, Matrix.zero_apply, zero_sub, neg_eq_zero]
    simp only [rowInner, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    calc
      _ = (∑ i, d i * Y i a * Y i j * Y i c) * b j := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        change d i * Y i a * (Y i j * b j * Y i c) = _
        ring
      _ = 0 := by rw [h.third a j c, zero_mul]
  rw [weightedProjector, gram, Matrix.smul_mul, Matrix.mul_assoc Y _ (diagonal d),
    Matrix.mul_assoc, hz, Matrix.mul_zero, smul_zero]

omit [DecidableEq κ] in
theorem weighted_tangent_pairing (d : ι → ℝ) (ht : Tangent Y V) (W : Matrix ι κ ℝ) :
    pairing V (diagonal d * tangentProject Y W) = pairing V (diagonal d * W) := by
  have hd : (diagonal d).IsHermitian := isHermitian_diagonal_of_self_adjoint _ (by ext; simp)
  have ht' : Tangent Y (diagonal d * V) := by
    intro i
    simp only [diagonal_mul, mul_left_comm (Y i _) (d i), ← mul_sum, ht i, mul_zero]
  rw [pairing_mul_swap hd, pairing_comm, pairing_tangentProject ht', pairing_comm,
    pairing_mul_swap hd]

omit [DecidableEq κ] in
theorem weighted_orthogonal (ht : Tangent Y W) (hm : ∀ j, ∑ i, d i * W i j = 0) (b : κ → ℝ) :
    pairing W (diagonal d * constantMode Y b) = 0 := by
  rw [constantMode, weighted_tangent_pairing d ht,
    pairing_mul_swap (isHermitian_diagonal_of_self_adjoint d (by ext; simp)), pairing_comm]
  exact pairing_constant_of_zero_sum b (by simpa only [diagonal_mul] using hm)

variable [Nonempty ι] [Nonempty κ]

omit [Nonempty κ] in
theorem weightedMean_constantMode (h : WeightedMoments d Y) (b : κ → ℝ) :
    weightedMean d * constantMode Y b =
      (1 - 1 / (Fintype.card κ : ℝ)) • rowConstant b := by
  have ht := h.mass
  ext i j
  rw [Matrix.mul_apply]
  simp only [weightedMean_apply, mul_assoc, ← mul_sum, weighted_columnSum_constantMode h,
    Matrix.smul_apply, smul_eq_mul, rowConstant, of_apply]
  rw [← mul_assoc, mul_sub, one_div, inv_mul_cancel₀ ht.ne', ← mul_div_assoc,
    inv_mul_cancel₀ ht.ne']

omit [Nonempty κ] in
/-- The unique split is obtained by dividing the weighted column sums by cT. -/
theorem weighted_decomposition (h : WeightedMoments d Y) (hk : 2 ≤ Fintype.card κ)
    (ht : Tangent Y V) :
    ∃! z : (κ → ℝ) × Matrix ι κ ℝ,
      V = constantMode Y z.1 + z.2 ∧ Tangent Y z.2 ∧ (∀ j, ∑ i, d i * z.2 i j = 0) := by
  let T := ∑ i, d i
  let k : ℝ := Fintype.card κ
  have hk2 : 2 ≤ k := by change (2 : ℝ) ≤ Fintype.card κ; exact_mod_cast hk
  have hk0 : 0 < k := by linarith
  have hT : 0 < T := h.mass
  have hρ : 0 < T - T / k := by
    rw [sub_pos, div_lt_iff₀ hk0]
    nlinarith
  let b : κ → ℝ := fun j => (∑ i, d i * V i j) / (T - T / k)
  let W := V - constantMode Y b
  have hsum (j : κ) : ∑ i, d i * W i j = 0 := by
    simp only [W, Matrix.sub_apply, mul_sub, sum_sub_distrib, weighted_columnSum_constantMode h]
    change _ - (T - T / k) * ((∑ i, d i * V i j) / (T - T / k)) = 0
    rw [mul_comm (T - T / k), div_mul_cancel₀ _ hρ.ne', sub_self]
  refine ⟨(b, W), ⟨?_, tangent_sub ht (tangentProject_tangent h.feasible _), hsum⟩, ?_⟩
  · change V = constantMode Y b + (V - constantMode Y b)
    abel
  · rintro ⟨b', W'⟩ ⟨hV, _, hw⟩
    change V = constantMode Y b' + W' at hV
    change ∀ j, ∑ i, d i * W' i j = 0 at hw
    have hb : b' = b := by
      funext j
      dsimp [b]
      rw [hV]
      simp only [Matrix.add_apply, mul_add, sum_add_distrib, weighted_columnSum_constantMode h,
        hw, add_zero]
      change b' j = (T - T / k) * b' j / (T - T / k)
      rw [mul_comm, mul_div_cancel_right₀ _ hρ.ne']
    rw [hb] at hV ⊢
    have hW : W' = W := by
      change W' = V - constantMode Y b
      rw [hV]
      abel
    rw [hW]

omit [Nonempty κ] in
private theorem weighted_cross_cost (h : WeightedMoments d Y) (a : ℝ) (b : κ → ℝ)
    (ht : Tangent Y V) :
    pairing V (weightedCost d a Y * constantMode Y b) =
      a * (1 - 1 / (Fintype.card κ : ℝ)) * pairing V (diagonal d * constantMode Y b) := by
  rw [weightedCost, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul,
    weightedProjector_constantMode h, add_zero, weightedMean_constantMode h, smul_smul,
    Matrix.mul_smul, pairing_smul_right, constantMode, weighted_tangent_pairing d ht]

private theorem weighted_residual_cost (h : WeightedMoments d Y) (a : ℝ)
    (hm : ∀ j, ∑ i, d i * W i j = 0) :
    pairing W (weightedCost d a Y * W) - pairing W (diagonal d * W) =
      -weightedNormSq d ((1 - weightedProjector d Y) * W) := by
  have hz : weightedMean d * W = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [weightedMean_apply, mul_assoc, ← mul_sum, hm, mul_zero, Matrix.zero_apply]
  have he : (diagonal d * weightedProjector d Y).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
      diagonal_transpose, weightedProjector_adjoint]
  have hsym : (diagonal d).IsHermitian := isHermitian_diagonal_of_self_adjoint _ (by ext; simp)
  have hp :
      pairing (weightedProjector d Y * W) (diagonal d * (weightedProjector d Y * W)) =
        pairing W (diagonal d * (weightedProjector d Y * W)) := by
    rw [← Matrix.mul_assoc, pairing_mul_swap he, Matrix.mul_assoc, ← Matrix.mul_assoc
      (weightedProjector d Y) _ W, weightedProjector_idem h, Matrix.mul_assoc]
  rw [weightedCost, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, hz, smul_zero, zero_add,
    weightedNormSq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, pairing_sub_left,
    pairing_sub_right, pairing_sub_right, hp, pairing_mul_swap hsym (weightedProjector d Y * W)]
  ring

/-- Equation (decomp) for the unique pair from weighted_decomposition. -/
theorem weighted_hessian_split (h : WeightedMoments d Y) {a : ℝ} (ha : 0 ≤ a)
    (b : κ → ℝ) (ht : Tangent Y W) (hm : ∀ j, ∑ i, d i * W i j = 0) :
    hessianForm (weightedCost d a Y) Y (constantMode Y b + W) / 2 =
      (a * (1 - 1 / (Fintype.card κ : ℝ)) - 1) * weightedNormSq d (constantMode Y b) -
        weightedNormSq d ((1 - weightedProjector d Y) * W) := by
  let C := constantMode Y b
  let Q := weightedCost d a Y
  let D := diagonal d
  have hC : Tangent Y C := tangentProject_tangent h.feasible _
  have hWD : pairing W (D * C) = 0 := weighted_orthogonal ht hm b
  have hCD : pairing C (D * W) = 0 :=
    (pairing_mul_swap (isHermitian_diagonal_of_self_adjoint d (by ext; simp)) _ _).trans hWD
  have hWQ : pairing W (Q * C) = 0 := by
    rw [weighted_cross_cost h a b ht, weighted_orthogonal ht hm, mul_zero]
  have hCQ : pairing C (Q * W) = 0 := (pairing_mul_swap (weightedCost_psd h ha).isHermitian _ _).trans hWQ
  have hc := weighted_cross_cost h a b hC
  have hr := weighted_residual_cost h a hm
  rw [hessianForm, slack, weightedCost_multiplier h, ← pairing_mul_right, Matrix.sub_mul,
    pairing_sub_right]
  simp only [Matrix.mul_add, pairing_add_left, pairing_add_right]
  change -2 * ((pairing C (D*C) + pairing W (D*C) + (pairing C (D*W) + pairing W (D*W))) -
    (pairing C (Q*C) + pairing W (Q*C) + (pairing C (Q*W) + pairing W (Q*W)))) / 2 = _
  rw [hWD, hCD, hWQ, hCQ, weightedNormSq]
  change pairing W (Q*W) - pairing W (D*W) = _ at hr
  linarith only [hr, hc]

/-- Subcritical and critical nonpositive curvature, with no fourth moments needed. -/
theorem weighted_secondOrder (h : WeightedMoments d Y) (hk : 2 ≤ Fintype.card κ)
    {a : ℝ} (ha : 0 ≤ a) (hc : a ≤ (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) :
    SecondOrder (weightedCost d a Y) Y := by
  have hk2 : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < Fintype.card κ := by linarith
  have hk1 : (0 : ℝ) < (Fintype.card κ : ℝ) - 1 := by linarith
  have hneg : a * (1 - 1 / (Fintype.card κ : ℝ)) - 1 ≤ 0 := by
    rw [le_div_iff₀ hk1] at hc
    field_simp
    linarith
  refine ⟨weightedCost_stationary h a, ?_⟩
  intro V hV
  obtain ⟨⟨b,W⟩, ⟨hv, ht, hm⟩, _⟩ := weighted_decomposition h hk hV
  change V = constantMode Y b + W at hv
  rw [hv, zero_mul]
  have hle := mul_nonpos_of_nonpos_of_nonneg hneg (weightedNormSq_nonneg h.positive (constantMode Y b))
  have hn := weightedNormSq_nonneg h.positive ((1 - weightedProjector d Y) * W)
  linarith only [hle, hn, weighted_hessian_split h ha b ht hm]

/-- Converse at the critical value, including rank, unique SDP optimizer and exact equality. -/
theorem weighted_critical (h : WeightedMoments d Y) (hk : 2 ≤ Fintype.card κ) :
    let k : ℝ := Fintype.card κ
    let Q := weightedCost d (k / (k - 1)) Y
    Q.PosSemidef ∧ Q.rank = Fintype.card κ + 1 ∧ SecondOrder Q Y ∧
      objective Q Y = (k - 1) / k * sdp Q ∧
      opt Q = sdp Q ∧ ∀ X ∈ elliptope, pairing Q X = sdp Q → X = allOnes := by
  let k : ℝ := Fintype.card κ
  have hk2 : 2 ≤ k := by change (2:ℝ) ≤ Fintype.card κ; exact_mod_cast hk
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have ha : 1 < k / (k - 1) := (lt_div_iff₀ hk1).mpr (by linarith)
  have ha0 : 0 < k / (k - 1) := by linarith
  obtain ⟨ho,hs,hu⟩ := weightedCost_optima h ha
  refine ⟨weightedCost_psd h ha0.le, weightedCost_rank h ha0,
    weighted_secondOrder h hk ha0.le le_rfl, ?_, ho.trans hs.symm, ?_⟩
  · change objective (weightedCost d (k / (k-1)) Y) Y =
      (k-1)/k * sdp (weightedCost d (k / (k-1)) Y)
    rw [weightedCost_value h, hs]
    field_simp
  · intro X hX he
    exact hu X hX (he.trans hs)

end
end SharpPSD
