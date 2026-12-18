module

public import SharpPSD.Model

/-! The cost-rank threshold of section 3. The proof uses the range of the
stationarity equation and treats zero cost rows within the original index type. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def quadratic (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ (A *ᵥ x)

omit [DecidableEq ι] in
theorem binaryValue_eq_quadratic (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    binaryValue A x = quadratic A x := by
  simp only [binaryValue, pairing, quadratic, dotProduct, mulVec, vecMulVec_apply, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

omit [DecidableEq ι] [DecidableEq κ] in
theorem pairing_outer_gram (A : Matrix ι ι ℝ) (x : ι → ℝ) (z : κ → ℝ) :
    pairing A (gram (vecMulVec x z)) = quadratic A x * (∑ a, z a * z a) := by
  have hg (i j : ι) : gram (vecMulVec x z) i j = (x i * x j) * (∑ a, z a * z a) := by
    simp only [gram_apply, vecMulVec_apply, mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  rw [← binaryValue_eq_quadratic, binaryValue]
  simp only [pairing, hg, vecMulVec_apply, ← mul_assoc, ← sum_mul]

private theorem exists_perpendicular (y : κ → ℝ)
    (hy : ∑ a, y a * y a = 1) (hk : 2 ≤ Fintype.card κ) :
    ∃ z : κ → ℝ, z ≠ 0 ∧ y ⬝ᵥ z = 0 := by
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, ha⟩ : ∃ a, y a ≠ 0 := by
    by_contra! h
    simp [h] at hy
  obtain ⟨b, hba⟩ := exists_ne a
  let z : κ → ℝ := Pi.single a (y b) - Pi.single b (y a)
  refine ⟨z, ?_, ?_⟩
  · intro h
    have hz := congrFun h b
    exact ha (by simpa [z, Pi.single_eq_of_ne hba] using hz)
  · simp [z, dotProduct_sub, dotProduct_single, mul_comm]

omit [DecidableEq κ] in
private theorem sum_sq_positive {z : κ → ℝ} (hz : z ≠ 0) :
    0 < ∑ a, z a * z a := by
  obtain ⟨a, ha⟩ : ∃ a, z a ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  exact (mul_self_pos.mpr ha).trans_le
    (single_le_sum (f := fun b => z b * z b) (fun b _ => mul_self_nonneg _) (mem_univ a))

theorem multiplier_ge_diag {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ) (hc : ConcaveAt Q Y 0) (i : ι) :
    Q i i ≤ multiplier Q Y i := by
  obtain ⟨z, hz, hperp⟩ := exists_perpendicular (Y i) (hY i) hk
  let x : ι → ℝ := Pi.single i 1
  have hT : Tangent Y (vecMulVec x z) := by
    intro j
    change ∑ a, Y j a * (x j * z a) = 0
    by_cases h : j = i
    · subst j
      simpa only [x, Pi.single_eq_same, one_mul, dotProduct] using hperp
    · simp [x, Pi.single_eq_of_ne h]
  have h := hc _ hT
  rw [zero_mul, hessianForm, pairing_outer_gram] at h
  have hq : quadratic (slack Q Y) x = multiplier Q Y i - Q i i := by
    simp [quadratic, x, slack, Matrix.col]
  rw [hq] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (by linarith) (sum_sq_positive hz))

theorem zero_cost_row {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (i : ι)
    (hi : Q i i = 0) (j : ι) : Q i j = 0 := by
  have h : Q *ᵥ Pi.single i 1 = 0 := hQ.dotProduct_mulVec_zero_iff.mp (by
    simp [Matrix.col, hi])
  have hj := congrFun h j
  rw [mulVec_single_one] at hj
  have hs : Q j i = Q i j := by simpa using hQ.isHermitian.apply i j
  exact hs ▸ hj

omit [DecidableEq κ] in
private theorem zero_multiplier {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (Y : Matrix ι κ ℝ) {i : ι} (hi : Q i i = 0) : multiplier Q Y i = 0 := by
  simp [multiplier, zero_cost_row hQ i hi]

omit [DecidableEq κ] in
private theorem zero_slack_row {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (Y : Matrix ι κ ℝ) {i : ι} (hi : Q i i = 0) (j : ι) : slack Q Y i j = 0 := by
  simp [slack, diagonal_apply, zero_multiplier hQ Y hi, zero_cost_row hQ i hi]

/-- In the full-rank branch the range of QY equals the range of Q.
In the other branch a tangent test can be supported on the nonzero cost rows. -/
theorem cost_rank_dual_slack_or_null {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    (hrank : Function.Injective (Q * Y).mulVec → Q.rank ≤ Fintype.card κ) (hso : SecondOrder Q Y) :
    (slack Q Y).PosSemidef := by
  let D := diagonal (multiplier Q Y)
  let A := slack Q Y
  have hD : D.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (by
    ext i
    simp)
  have hA : A.IsHermitian := hD.sub hQ.isHermitian
  have hsym (i j : ι) : A i j = A j i := by simpa using hA.apply j i
  have hnonneg (i : ι) : 0 ≤ multiplier Q Y i :=
    hQ.diag_nonneg.trans (multiplier_ge_diag hY hk hso.2 i)
  have hDY : D * Y = Q * Y := by
    have hstat := hso.1
    change (D - Q) * Y = 0 at hstat
    exact sub_eq_zero.mp (by simpa only [Matrix.sub_mul] using hstat)
  have hAY (z : κ → ℝ) : A *ᵥ (Y *ᵥ z) = 0 := by
    rw [mulVec_mulVec]
    have h := hso.1
    change A * Y = 0 at h
    rw [h, zero_mulVec]
  apply PosSemidef.of_dotProduct_mulVec_nonneg hA
  intro x
  change 0 ≤ quadratic A x
  by_cases hinj : Function.Injective (Q * Y).mulVec
  · have hrange : LinearMap.range (Q * Y).mulVecLin = LinearMap.range Q.mulVecLin := by
      refine Submodule.eq_of_le_of_finrank_le ?_ ?_
      · rw [Matrix.mulVecLin_mul]
        exact LinearMap.range_comp_le_range _ _
      · rw [LinearMap.finrank_range_of_inj (f := (Q * Y).mulVecLin) hinj,
          Module.finrank_fintype_fun_eq_card]
        exact hrank hinj
    have hx : Q *ᵥ x ∈ LinearMap.range (Q * Y).mulVecLin := by
      rw [hrange]
      exact ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hx
    change (Q * Y) *ᵥ z = Q *ᵥ x at hz
    let w := x - Y *ᵥ z
    have hQw : Q *ᵥ w = 0 := by
      change Q *ᵥ (x - Y *ᵥ z) = 0
      rw [mulVec_sub, mulVec_mulVec, hz, sub_self]
    have hAw : A *ᵥ w = A *ᵥ x := by simp [w, mulVec_sub, hAY]
    have horth : (Y *ᵥ z) ⬝ᵥ (A *ᵥ x) = 0 := by
      have h := hA.star_dotProduct_mulVec_comm (Y *ᵥ z) x
      simpa [hAY] using h
    have hqw : quadratic A w = quadratic A x := by
      simp [quadratic, hAw, w, sub_dotProduct, horth]
    rw [← hqw]
    change 0 ≤ w ⬝ᵥ ((D - Q) *ᵥ w)
    rw [sub_mulVec, hQw, sub_zero, dotProduct]
    apply sum_nonneg
    intro i _
    rw [mulVec_diagonal]
    change 0 ≤ w i * (multiplier Q Y i * w i)
    rw [mul_left_comm]
    exact mul_nonneg (hnonneg i) (mul_self_nonneg _)
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨u, v, huv, hne⟩ := hinj
    let z := u - v
    have hz : z ≠ 0 := sub_ne_zero.mpr hne
    have hDz : D *ᵥ (Y *ᵥ z) = 0 := by
      rw [mulVec_mulVec, hDY, mulVec_sub, huv, sub_self]
    let x' : ι → ℝ := fun i => if Q i i = 0 then 0 else x i
    have hT : Tangent Y (vecMulVec x' z) := by
      intro i
      change ∑ a, Y i a * (x' i * z a) = 0
      by_cases hi : Q i i = 0
      · simp [x', hi]
      · have hd : multiplier Q Y i ≠ 0 :=
          (lt_of_lt_of_le (lt_of_le_of_ne hQ.diag_nonneg (Ne.symm hi))
            (multiplier_ge_diag hY hk hso.2 i)).ne'
        have h := congrFun hDz i
        have hz' : (Y *ᵥ z) i = 0 := by
          rw [mulVec_diagonal] at h
          exact (mul_eq_zero.mp h).resolve_left hd
        simp_rw [mul_left_comm (Y i _) (x' i), ← mul_sum]
        change x' i * (Y *ᵥ z) i = 0
        rw [hz', mul_zero]
    have h := hso.2 _ hT
    rw [zero_mul, hessianForm, pairing_outer_gram] at h
    have hpos : 0 ≤ quadratic A x' :=
      nonneg_of_mul_nonneg_left (by linarith) (sum_sq_positive hz)
    have hAx : A *ᵥ x' = A *ᵥ x := by
      funext i
      simp only [mulVec, dotProduct]
      apply sum_congr rfl
      intro j _
      by_cases hj : Q j j = 0
      · rw [hsym, show A j i = 0 from zero_slack_row hQ Y hj _]
        simp
      · simp [x', hj]
    have hquad : quadratic A x' = quadratic A x := by
      simp only [quadratic, hAx, dotProduct]
      apply sum_congr rfl
      intro i _
      by_cases hi : Q i i = 0
      · have hr : (A *ᵥ x) i = 0 := by simp [mulVec, dotProduct, A, zero_slack_row hQ Y hi]
        simp [hr]
      · simp [x', hi]
    exact hquad ▸ hpos

theorem cost_rank_dual_slack {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    (hrank : Q.rank ≤ Fintype.card κ) (hso : SecondOrder Q Y) :
    (slack Q Y).PosSemidef :=
  cost_rank_dual_slack_or_null hQ hY hk (fun _ => hrank) hso

/-- Theorem 3.1, for the PSD cost rank and the manuscript's width restriction. -/
theorem cost_rank_threshold {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    (hrank : Q.rank ≤ Fintype.card κ) (hso : SecondOrder Q Y) :
    objective Q Y = sdp Q :=
  slack_certificate hY (cost_rank_dual_slack hQ hY hk hrank hso)

/-- The tangent quadratic form has a strictly positive direction at a nonglobal stationary point. -/
theorem cost_rank_positive_direction {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    (hrank : Q.rank ≤ Fintype.card κ) (hs : Stationary Q Y)
    (hsub : objective Q Y < sdp Q) :
    ∃ V, Tangent Y V ∧ 0 < hessianForm Q Y V := by
  by_contra! h
  have hc : ConcaveAt Q Y 0 := by
    intro V hV
    simpa only [zero_mul] using h V hV
  exact hsub.ne (cost_rank_threshold hQ hY hk hrank ⟨hs, hc⟩)

end
end SharpPSD
