module

public import SharpPSD.Sharpness

/-! The four invariant tangent spaces of Appendix A (spherical fourth moments). Matrices acting on
the right of the factor use the transpose of the paper's row-vector operator. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

def symmetricMode (Y : Matrix ι κ ℝ) (B : Matrix κ κ ℝ) : Matrix ι κ ℝ :=
  tangentProject Y (Y*B)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [DecidableEq κ] [Nonempty κ] in
theorem rotationMode_tangent (Y : Matrix ι κ ℝ) {B : Matrix κ κ ℝ} (hB : Bᵀ = -B) :
    Tangent Y (Y*B) := by
  intro i
  simp only [Matrix.mul_apply, mul_sum]
  have h (a b : κ) : B a b = -B b a := congrFun (congrFun hB b) a
  have hs := sum_comm (s := univ) (t := univ) (f := fun a b => Y i a * (Y i b * B b a))
  have hn : ∑ a, ∑ b, Y i b * (Y i a * B a b) =
      -(∑ a, ∑ b, Y i a * (Y i b * B b a)) := by
    simp only [← sum_neg_distrib]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    rw [h a b]
    ring
  linarith

omit [DecidableEq ι] [Nonempty ι] [DecidableEq κ] [Nonempty κ] in
theorem columnSum_rotationMode {Y : Matrix ι κ ℝ} (hcenter : ∀ j, ∑ i, Y i j = 0)
    (B : Matrix κ κ ℝ) (b : κ) : ∑ i, (Y*B) i b = 0 := by
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp [← sum_mul, hcenter]

omit [DecidableEq ι] [Nonempty ι] [DecidableEq κ] [Nonempty κ] in
theorem columnSum_symmetricMode {Y : Matrix ι κ ℝ} (hcenter : ∀ j, ∑ i, Y i j = 0)
    (h3 : ThirdMoment Y) (B : Matrix κ κ ℝ) (b : κ) : ∑ i, symmetricMode Y B i b = 0 := by
  simp only [symmetricMode, tangentProject_apply, sum_sub_distrib]
  rw [columnSum_rotationMode hcenter B, zero_sub, neg_eq_zero]
  simp only [rowInner, Matrix.mul_apply, mul_sum, sum_mul]
  have h (i : ι) (p q : κ) :
      Y i p * (Y i q * B q p) * Y i b = (Y i p * Y i q * Y i b) * B q p := by ring
  simp only [h]
  rw [sum_comm]
  apply sum_eq_zero
  intro p _
  rw [sum_comm]
  have hm (q : κ) := h3 p q b
  simp [← sum_mul, hm]

omit [DecidableEq ι] [Nonempty ι] [Nonempty κ] in
private theorem fourth_contraction {Y : Matrix ι κ ℝ} (h4 : FourthMoment Y)
    (B : Matrix κ κ ℝ) (a b : κ) :
    ∑ i, Y i a * (rowInner Y (Y*B) i * Y i b) =
      ((Fintype.card ι : ℝ) / ((Fintype.card κ : ℝ)*((Fintype.card κ : ℝ)+2))) *
        (delta a b * B.trace + B a b + B b a) := by
  let c : ℝ := (Fintype.card ι : ℝ) / ((Fintype.card κ : ℝ)*((Fintype.card κ : ℝ)+2))
  calc
    _ = ∑ i, ∑ p, ∑ q, (Y i a * Y i b * Y i q * Y i p) * B q p := by
      simp only [rowInner, Matrix.mul_apply, mul_sum, sum_mul]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      ring
    _ = ∑ p, ∑ q, (∑ i, Y i a * Y i b * Y i q * Y i p) * B q p := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
      simp only [sum_mul]
    _ = _ := by
      have hm (p q : κ) := h4 a b q p
      simp only [hm]
      change ∑ p, ∑ q, c * (delta a b * delta q p + delta a q * delta b p +
        delta a p * delta b q) * B q p = _
      simp only [mul_assoc c, ← mul_sum]
      congr 1
      simp only [add_mul, sum_add_distrib, mul_assoc, delta, ite_mul, zero_mul,
        mul_ite, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true, trace]
      have hb (p : κ) : ∑ q, (if b = p then if a = q then B q p else 0 else 0) =
          if b = p then B a p else 0 := by
        by_cases h : b = p <;> simp [h]
      have hsum : ∑ p, ∑ q, (if b = p then if a = q then B q p else 0 else 0) =
          ∑ p, (if b = p then B a p else 0) := sum_congr rfl (fun p _ => hb p)
      simp only [one_mul]
      rw [hsum]
      simp only [sum_ite_eq, mem_univ, ite_true, Matrix.diag]
      split_ifs <;> simp

omit [DecidableEq ι] [Nonempty ι] [Nonempty κ] in
theorem transpose_mul_symmetricMode {Y : Matrix ι κ ℝ} (hY : CenteredTight Y)
    (h4 : FourthMoment Y) {B : Matrix κ κ ℝ} (hB : Bᵀ = B) (htr : B.trace = 0)
    (hk : 0 < (Fintype.card κ : ℝ)) :
    Yᵀ * symmetricMode Y B = ((Fintype.card ι : ℝ) / ((Fintype.card κ : ℝ) + 2)) • B := by
  have hsub : symmetricMode Y B = Y*B - of (fun i b => rowInner Y (Y*B) i * Y i b) := by
    rfl
  rw [hsub, Matrix.mul_sub, ← Matrix.mul_assoc, hY.tight, Matrix.smul_mul, Matrix.one_mul]
  ext a b
  have hsym : B b a = B a b := congrFun (congrFun hB a) b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  change _ - (∑ i, Y i a * (rowInner Y (Y*B) i * Y i b)) = _
  rw [fourth_contraction h4, htr, mul_zero, zero_add, hsym]
  have hk2 : (0 : ℝ) < (Fintype.card κ : ℝ) + 2 := by positivity
  field_simp
  ring

private theorem frame_hessian_action {Y : Matrix ι κ ℝ} (hY : CenteredTight Y)
    (a : ℝ) (V : Matrix ι κ ℝ) :
    hessianAction (frameCost a Y) Y V = (2:ℝ) • tangentProject Y ((frameCost a Y - 1)*V) := by
  rw [hessianAction, slack, frameCost_multiplier hY, diagonal_one, ← neg_sub (frameCost a Y),
    Matrix.neg_mul, ← neg_one_smul ℝ ((frameCost a Y - 1)*V), tangentProject_smul, smul_smul]
  norm_num

/-- The projected constant fields carry the first eigenvalue in Appendix A (spherical fourth moments). -/
theorem hessian_constant_mode {Y : Matrix ι κ ℝ} (hY : CenteredTight Y) (h3 : ThirdMoment Y)
    (a : ℝ) (b : κ → ℝ) :
    hessianAction (frameCost a Y) Y (constantMode Y b) =
      (2*(a*((Fintype.card κ : ℝ)-1)/Fintype.card κ-1)) • constantMode Y b := by
  rw [frame_hessian_action hY, projected_action_constant hY h3, smul_smul]
  congr 1
  have hk : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  field_simp

private theorem action_zero_mean {Y V : Matrix ι κ ℝ} (hY : CenteredTight Y) (a c : ℝ)
    (hV : Tangent Y V) (hmean : ∀ b, ∑ i, V i b = 0)
    (hproj : tangentProject Y (frameProjector Y * V) = c • V) :
    hessianAction (frameCost a Y) Y V = (2*(c-1)) • V := by
  have hm : (meanProjector : Matrix ι ι ℝ) * V = 0 := by
    rw [meanProjector_mul]
    ext i j
    simp [rowConstant, hmean]
  rw [frame_hessian_action hY]
  simp only [Matrix.sub_mul, Matrix.one_mul, frameCost, Matrix.add_mul,
    Matrix.smul_mul, hm, smul_zero, zero_add, tangentProject_sub, tangentProject_eq_of_tangent hV,
    hproj]
  rw [show c • V - V = (c-1) • V by rw [sub_smul, one_smul], smul_smul]

theorem hessian_rotation_mode {Y : Matrix ι κ ℝ} (hY : CenteredTight Y) (a : ℝ)
    {B : Matrix κ κ ℝ} (hB : Bᵀ = -B) :
    hessianAction (frameCost a Y) Y (Y*B) = 0 := by
  have ht := rotationMode_tangent Y hB
  have hp : frameProjector Y * (Y*B) = Y*B := by
    rw [← Matrix.mul_assoc, frameProjector, gram, Matrix.smul_mul, Matrix.mul_assoc, hY.tight,
      Matrix.mul_smul, Matrix.mul_one, smul_smul]
    have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hk : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    rw [show (Fintype.card κ : ℝ) / Fintype.card ι * ((Fintype.card ι : ℝ) / Fintype.card κ) = 1
      by field_simp, one_smul]
  have h := action_zero_mean hY a 1 ht (columnSum_rotationMode hY.centered B) (by
    rw [hp, tangentProject_eq_of_tangent ht, one_smul])
  simpa using h

theorem hessian_symmetric_mode {Y : Matrix ι κ ℝ} (hY : CenteredTight Y)
    (h3 : ThirdMoment Y) (h4 : FourthMoment Y) (a : ℝ)
    {B : Matrix κ κ ℝ} (hB : Bᵀ = B) (htr : B.trace = 0) :
    hessianAction (frameCost a Y) Y (symmetricMode Y B) =
      (-4 / ((Fintype.card κ : ℝ)+2)) • symmetricMode Y B := by
  let k : ℝ := Fintype.card κ
  let n : ℝ := Fintype.card ι
  have hk : (0 : ℝ) < k := by change (0:ℝ) < Fintype.card κ; exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) < n := by change (0:ℝ) < Fintype.card ι; exact_mod_cast Fintype.card_pos
  have ht : Tangent Y (symmetricMode Y B) := tangentProject_tangent hY.feasible _
  have h := action_zero_mean hY a (k/(k+2)) ht (columnSum_symmetricMode hY.centered h3 B) (by
    rw [frameProjector, gram, Matrix.smul_mul, Matrix.mul_assoc,
      transpose_mul_symmetricMode hY h4 hB htr hk, Matrix.mul_smul, smul_smul, tangentProject_smul]
    change (k/n*(n/(k+2))) • symmetricMode Y B = _
    rw [show k/n*(n/(k+2)) = k/(k+2) by field_simp])
  rw [h]
  congr 1
  change 2*(k/(k+2)-1) = -4/(k+2)
  field_simp
  ring

theorem hessian_zero_moment_mode {Y V : Matrix ι κ ℝ} (hY : CenteredTight Y) (a : ℝ)
    (hV : Tangent Y V) (hmean : ∀ b, ∑ i, V i b = 0) (hcross : Yᵀ * V = 0) :
    hessianAction (frameCost a Y) Y V = (-2:ℝ) • V := by
  have h := action_zero_mean hY a 0 hV hmean (by
    simp [frameProjector, gram, Matrix.smul_mul, Matrix.mul_assoc, hcross, tangentProject, rowInner]
    rfl)
  simpa using h

omit [DecidableEq ι] [Nonempty ι] [DecidableEq κ] [Nonempty κ] in
theorem pairing_cross (Y V : Matrix ι κ ℝ) (B : Matrix κ κ ℝ) :
    pairing V (Y*B) = pairing (Yᵀ*V) B := by
  simp only [pairing, Matrix.mul_apply, transpose_apply, mul_sum, sum_mul]
  rw [sum_comm (f := fun i b => ∑ a, V i b * (Y i a * B a b))]
  rw [sum_comm (f := fun a b => ∑ i, Y i a * V i b * B a b)]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  ring

omit [DecidableEq ι] [Nonempty ι] [DecidableEq κ] [Nonempty κ] in
theorem trace_cross_zero {Y V : Matrix ι κ ℝ} (hV : Tangent Y V) :
    (Yᵀ * V).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply]
  rw [sum_comm]
  have h (i : ι) := hV i
  simp only [h, sum_const_zero]

omit [DecidableEq ι] [Nonempty ι] [Nonempty κ] in
theorem transpose_mul_rotation {Y : Matrix ι κ ℝ} (hY : CenteredTight Y)
    (B : Matrix κ κ ℝ) :
    Yᵀ * (Y*B) = ((Fintype.card ι : ℝ)/Fintype.card κ) • B := by
  rw [← Matrix.mul_assoc, hY.tight, Matrix.smul_mul, Matrix.one_mul]

omit [DecidableEq ι] in
/-- The four modes span every tangent field. The fourth space has zero column
sum and zero first mixed moment with the frame. -/
theorem tangent_mode_decomposition {Y V : Matrix ι κ ℝ} (hY : CenteredTight Y)
    (h3 : ThirdMoment Y) (h4 : FourthMoment Y) (hk : 2 ≤ Fintype.card κ)
    (hV : Tangent Y V) :
    ∃ (b : κ → ℝ) (R S : Matrix κ κ ℝ) (Z : Matrix ι κ ℝ),
      Rᵀ = -R ∧ Sᵀ = S ∧ S.trace = 0 ∧ Tangent Y Z ∧
      (∀ j, ∑ i, Z i j = 0) ∧ Yᵀ*Z = 0 ∧
      V = constantMode Y b + Y*R + symmetricMode Y S + Z := by
  let n : ℝ := Fintype.card ι
  let k : ℝ := Fintype.card κ
  have hn : 0 < n := by change (0:ℝ) < Fintype.card ι; exact_mod_cast Fintype.card_pos
  have hk2 : 2 ≤ k := by change (2:ℝ) ≤ Fintype.card κ; exact_mod_cast hk
  have hk0 : 0 < k := by linarith
  have hk3 : 0 < k+2 := by positivity
  have hnρ : 0 < n - n/k := by rw [sub_pos, div_lt_iff₀ hk0]; nlinarith
  let b : κ → ℝ := fun j => (∑ i, V i j)/(n - n/k)
  let C := constantMode Y b
  let U := V-C
  have hU : Tangent Y U := tangent_sub hV (tangentProject_tangent hY.feasible _)
  have hm0 (j : κ) : ∑ i, U i j = 0 := by
    simp only [U, C, Matrix.sub_apply, sum_sub_distrib, columnSum_constantMode hY]
    change ∑ i, V i j - (n - n/k) * ((∑ i, V i j)/(n - n/k)) = 0
    rw [mul_comm (n - n/k), div_mul_cancel₀ _ hnρ.ne', sub_self]
  let M := Yᵀ * U
  let R := (k/n/2) • (M-Mᵀ)
  let S := ((k+2)/n/2) • (M+Mᵀ)
  have hR : Rᵀ = -R := by
    simp only [R, transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]
  have hS : Sᵀ = S := by
    simp only [S, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hSt : S.trace = 0 := by
    have ht : M.trace = 0 := trace_cross_zero hU
    simp [S, trace_smul, trace_add, trace_transpose, ht]
  let Z := U - Y*R - symmetricMode Y S
  have hZT : Tangent Y Z := tangent_sub (tangent_sub hU (rotationMode_tangent Y hR))
    (tangentProject_tangent hY.feasible _)
  refine ⟨b, R, S, Z, hR, hS, hSt, hZT, ?_, ?_, ?_⟩
  · intro j
    simp [Z, Matrix.sub_apply, sum_sub_distrib, hm0, columnSum_rotationMode hY.centered,
      columnSum_symmetricMode hY.centered h3]
  · change Yᵀ * (U - Y*R - symmetricMode Y S) = 0
    rw [Matrix.mul_sub, Matrix.mul_sub, transpose_mul_rotation hY,
      transpose_mul_symmetricMode hY h4 hS hSt hk0]
    change M - (n/k) • R - (n/(k+2)) • S = 0
    have hr : n/k * (k/n/2) = 1/2 := by field_simp
    have hs : n/(k+2) * ((k+2)/n/2) = 1/2 := by field_simp
    simp only [R, S, smul_smul, hr, hs]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  · change V = C + Y*R + symmetricMode Y S + Z
    dsimp only [Z, U]
    abel

omit [DecidableEq ι] [Nonempty ι] [DecidableEq κ] [Nonempty κ] in
theorem constant_mode_orthogonal {Y V : Matrix ι κ ℝ}
    (hV : Tangent Y V) (hmean : ∀ j, ∑ i, V i j = 0) (b : κ → ℝ) :
    pairing V (constantMode Y b) = 0 := by
  rw [constantMode, pairing_tangentProject hV]
  exact pairing_constant_of_zero_sum b hmean

omit [DecidableEq ι] [Nonempty ι] [DecidableEq κ] [Nonempty κ] in
theorem linear_mode_orthogonal {Y V : Matrix ι κ ℝ} (hcross : Yᵀ*V = 0)
    (B : Matrix κ κ ℝ) :
    pairing V (Y*B) = 0 := by
  rw [pairing_cross, hcross, pairing_comm, pairing_zero_right]

omit [DecidableEq ι] [Nonempty ι] [Nonempty κ] in
theorem rotation_symmetric_orthogonal {Y : Matrix ι κ ℝ} (hY : CenteredTight Y)
    {R S : Matrix κ κ ℝ} (hR : Rᵀ = -R) (hS : Sᵀ = S) :
    pairing (Y*R) (symmetricMode Y S) = 0 := by
  rw [symmetricMode, pairing_tangentProject (rotationMode_tangent Y hR),
    pairing_cross, transpose_mul_rotation hY, pairing_comm, pairing_smul_right]
  have h : pairing S R = 0 := by
    have hr (i j : κ) : R i j = -R j i := congrFun (congrFun hR j) i
    have hs (i j : κ) : S i j = S j i := congrFun (congrFun hS j) i
    have hz : pairing S R = -pairing S R := by
      simp only [pairing, ← sum_neg_distrib]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [hr j i, hs j i]
      ring
    linarith
  rw [h, mul_zero]

end
end SharpPSD
