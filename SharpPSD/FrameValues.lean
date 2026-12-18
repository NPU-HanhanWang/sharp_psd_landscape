module

public import SharpPSD.CostRank

/-! The projector family and its SDP optimizer. Only the first two frame moments
are needed here. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

structure CenteredTight (Y : Matrix ι κ ℝ) : Prop where
  feasible : Feasible Y
  centered : ∀ j, ∑ i, Y i j = 0
  tight : Yᵀ * Y = ((Fintype.card ι : ℝ) / Fintype.card κ) • (1 : Matrix κ κ ℝ)

variable [Nonempty ι] [Nonempty κ]

private theorem card_pos_real (α : Type*) [Fintype α] [Nonempty α] :
    (0 : ℝ) < Fintype.card α := by
  exact_mod_cast Fintype.card_pos

def allOnes : Matrix ι ι ℝ := vecMulVec (fun _ => 1) (fun _ => 1)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
@[simp] theorem allOnes_apply (i j : ι) : allOnes i j = 1 := by
  simp [allOnes, vecMulVec_apply]

omit [DecidableEq ι] in
theorem allOnes_rank : (allOnes : Matrix ι ι ℝ).rank = 1 := by
  let i : ι := Classical.choice ‹Nonempty ι›
  let e : Unit → ι := fun _ => i
  have he : (allOnes : Matrix ι ι ℝ).submatrix e e = (1 : Matrix Unit Unit ℝ) := by
    ext ⟨⟩ ⟨⟩
    simp
  have h := Matrix.rank_submatrix_le (allOnes : Matrix ι ι ℝ) e e
  rw [he, Matrix.rank_one] at h
  exact le_antisymm (rank_vecMulVec_le _ _) (by simpa using h)

def meanProjector : Matrix ι ι ℝ := (1 / (Fintype.card ι : ℝ)) • allOnes

def frameProjector (Y : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  ((Fintype.card κ : ℝ) / Fintype.card ι) • gram Y

def frameCost (a : ℝ) (Y : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  a • meanProjector + frameProjector Y

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
private theorem isHermitian_of_transpose {A : Matrix ι ι ℝ} (h : Aᵀ = A) :
    A.IsHermitian := by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using h

omit [DecidableEq ι] [Nonempty ι] in
private theorem meanProjector_hermitian : (meanProjector : Matrix ι ι ℝ).IsHermitian := by
  apply isHermitian_of_transpose
  ext i j
  simp [meanProjector]

omit [DecidableEq ι] [Nonempty κ] [DecidableEq κ] [Nonempty ι] in
theorem frameCost_psd {a : ℝ} (ha : 0 ≤ a) (Y : Matrix ι κ ℝ) :
    (frameCost a Y).PosSemidef := by
  have hJ : (allOnes : Matrix ι ι ℝ).PosSemidef :=
    binary_mem_elliptope (x := fun _ => 1) (fun _ => Or.inr rfl) |>.1
  exact ((hJ.smul (by positivity : 0 ≤ (1 : ℝ) / Fintype.card ι)).smul ha).add
    ((gram_psd Y).smul (by positivity))

omit [DecidableEq ι] [Nonempty ι] [Nonempty κ] in
private theorem meanProjector_mul_factor {Y : Matrix ι κ ℝ} (hY : CenteredTight Y) :
    (meanProjector : Matrix ι ι ℝ) * Y = 0 := by
  ext i j
  simp [meanProjector, Matrix.mul_apply, ← mul_sum, hY.centered]

omit [DecidableEq ι] in
private theorem frameProjector_mul_factor {Y : Matrix ι κ ℝ} (hY : CenteredTight Y) :
    frameProjector Y * Y = Y := by
  have hn := (card_pos_real ι).ne'
  have hk := (card_pos_real κ).ne'
  simp only [frameProjector, gram, Matrix.smul_mul, Matrix.mul_assoc, hY.tight, Matrix.mul_smul,
    Matrix.mul_one, smul_smul]
  rw [show ((Fintype.card κ : ℝ) / Fintype.card ι) *
      ((Fintype.card ι : ℝ) / Fintype.card κ) = 1 by field_simp, one_smul]

omit [DecidableEq ι] in
theorem frameCost_mul_factor {Y : Matrix ι κ ℝ} (hY : CenteredTight Y) (a : ℝ) :
    frameCost a Y * Y = Y := by
  simp [frameCost, Matrix.add_mul, Matrix.smul_mul, meanProjector_mul_factor hY,
    frameProjector_mul_factor hY]

omit [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] in
theorem multiplier_eq_rowDot (Q : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) (i : ι) :
    multiplier Q Y i = ∑ b, Y i b * (Q * Y) i b := by
  simp only [multiplier, gram_apply, Matrix.mul_apply, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro j _
  ring

omit [DecidableEq ι] in
theorem frameCost_multiplier {Y : Matrix ι κ ℝ} (hY : CenteredTight Y) (a : ℝ) :
    multiplier (frameCost a Y) Y = fun _ => 1 := by
  funext i
  rw [multiplier_eq_rowDot, frameCost_mul_factor hY]
  exact hY.feasible i

theorem frameCost_stationary {Y : Matrix ι κ ℝ} (hY : CenteredTight Y) (a : ℝ) :
    Stationary (frameCost a Y) Y := by
  simp only [Stationary, slack, frameCost_multiplier hY, diagonal_one, Matrix.sub_mul,
    Matrix.one_mul, frameCost_mul_factor hY, sub_self]

omit [DecidableEq ι] in
theorem frameCost_value {Y : Matrix ι κ ℝ} (hY : CenteredTight Y) (a : ℝ) :
    objective (frameCost a Y) Y = Fintype.card ι := by
  rw [← sum_multiplier, frameCost_multiplier hY]
  simp

omit [DecidableEq ι] in
private theorem meanProjector_idempotent :
    (meanProjector : Matrix ι ι ℝ) * meanProjector = meanProjector := by
  ext i j
  simp [meanProjector, Matrix.mul_apply, nsmul_eq_mul]

omit [DecidableEq ι] in
private theorem frameProjector_idempotent {Y : Matrix ι κ ℝ} (hY : CenteredTight Y) :
    frameProjector Y * frameProjector Y = frameProjector Y := by
  conv_lhs =>
    arg 2
    unfold frameProjector gram
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, frameProjector_mul_factor hY]
  rfl

omit [DecidableEq ι] [Nonempty ι] [Nonempty κ] in
private theorem meanProjector_mul_frameProjector {Y : Matrix ι κ ℝ} (hY : CenteredTight Y) :
    meanProjector * frameProjector Y = 0 := by
  rw [frameProjector, Matrix.mul_smul, gram, ← Matrix.mul_assoc, meanProjector_mul_factor hY]
  simp

omit [DecidableEq ι] [Nonempty ι] [Nonempty κ] in
private theorem frameProjector_mul_meanProjector {Y : Matrix ι κ ℝ} (hY : CenteredTight Y) :
    frameProjector Y * meanProjector = 0 := by
  have h := congrArg Matrix.conjTranspose (meanProjector_mul_frameProjector hY)
  have hf : (frameProjector Y).IsHermitian :=
    ((gram_psd Y).smul (by positivity : 0 ≤ (Fintype.card κ : ℝ) / Fintype.card ι)).isHermitian
  simpa only [conjTranspose_mul, conjTranspose_zero, hf.eq, meanProjector_hermitian.eq] using h

omit [DecidableEq ι] [Nonempty ι] in
private theorem psd_of_hermitian_idempotent {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hi : A * A = A) : A.PosSemidef := by
  simpa only [hA.eq, hi] using posSemidef_self_mul_conjTranspose A

private theorem meanComplement_psd : (1 - (meanProjector : Matrix ι ι ℝ)).PosSemidef := by
  apply psd_of_hermitian_idempotent (isHermitian_one.sub meanProjector_hermitian)
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, meanProjector_idempotent]
  abel

theorem frameComplement_psd {Y : Matrix ι κ ℝ} (hY : CenteredTight Y) :
    (1 - meanProjector - frameProjector Y).PosSemidef := by
  have hf : (frameProjector Y).IsHermitian :=
    ((gram_psd Y).smul (by positivity : 0 ≤ (Fintype.card κ : ℝ) / Fintype.card ι)).isHermitian
  apply psd_of_hermitian_idempotent ((isHermitian_one.sub meanProjector_hermitian).sub hf)
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    meanProjector_idempotent, frameProjector_idempotent hY,
    meanProjector_mul_frameProjector hY, frameProjector_mul_meanProjector hY]
  abel

omit [DecidableEq ι] [Nonempty ι] in
private theorem pairing_smul_left (a : ℝ) (A X : Matrix ι ι ℝ) :
    pairing (a • A) X = a * pairing A X := by
  simp only [pairing, Matrix.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

omit [DecidableEq ι] [Nonempty ι] in
private theorem pairing_add_left (A B X : Matrix ι ι ℝ) :
    pairing (A + B) X = pairing A X + pairing B X := by
  simp [pairing, add_mul, sum_add_distrib]

omit [DecidableEq κ] [Nonempty ι] [Nonempty κ] in
private theorem frameCost_upper {Y : Matrix ι κ ℝ} {a : ℝ}
    {X : Matrix ι ι ℝ} (hX : X ∈ elliptope) :
    (a - 1) * pairing (1 - meanProjector) X + pairing (1 - meanProjector - frameProjector Y) X =
      a * Fintype.card ι - pairing (frameCost a Y) X := by
  have h1 : pairing (1 : Matrix ι ι ℝ) X = Fintype.card ι := by
    rw [← diagonal_one, pairing_diagonal]
    simp [hX.2]
  simp only [frameCost, pairing_add_left, pairing_smul_left, pairing_sub_left, h1]
  ring

omit [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] in
private theorem pairing_gram_eq_sum_quadratic (A : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) :
    pairing A (gram U) = ∑ b, quadratic A (U.col b) := by
  simp only [← binaryValue_eq_quadratic, binaryValue, pairing, gram_apply, mul_sum, vecMulVec_apply, col]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_comm

omit [Nonempty ι] in
private theorem mul_eq_zero_of_pairing_eq_zero {A X : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hX : X.PosSemidef) (h : pairing A X = 0) : A * X = 0 := by
  obtain ⟨U, rfl⟩ := psd_has_gram hX
  rw [pairing_gram_eq_sum_quadratic] at h
  have hnonneg (b : ι) : 0 ≤ quadratic A (U.col b) := by
    simpa [quadratic] using hA.dotProduct_mulVec_nonneg (U.col b)
  have hcol (b : ι) : A *ᵥ U.col b = 0 := by
    have hb : quadratic A (U.col b) = 0 := le_antisymm
      (h ▸ single_le_sum (fun c _ => hnonneg c) (mem_univ b)) (hnonneg b)
    exact hA.dotProduct_mulVec_zero_iff.mp (by simpa [quadratic] using hb)
  have hAU : A * U = 0 := by
    ext i j
    exact congrFun (hcol j) i
  rw [gram, ← Matrix.mul_assoc, hAU, zero_mul]

omit [DecidableEq ι] [Nonempty κ] in
theorem frameCost_mul_ones {Y : Matrix ι κ ℝ} (hY : CenteredTight Y) (a : ℝ) :
    frameCost a Y *ᵥ (fun _ => 1) = fun _ => a := by
  have hn := (card_pos_real ι).ne'
  have hy : Yᵀ *ᵥ (fun _ => 1) = 0 := by
    funext j
    simpa [mulVec, dotProduct] using hY.centered j
  have hp : meanProjector *ᵥ (fun (_ : ι) => 1) = fun _ => 1 := by
    funext i
    simp [mulVec, dotProduct, meanProjector, nsmul_eq_mul, hn]
  simp [frameCost, frameProjector, gram, add_mulVec, smul_mulVec, ← mulVec_mulVec, hy, hp]
  ext i
  simp

/-- For a > 1, the maximum is the all-ones binary value and the all-ones matrix is its
unique SDP optimizer. -/
theorem frameCost_optima {Y : Matrix ι κ ℝ} (hY : CenteredTight Y) {a : ℝ} (ha : 1 < a) :
    opt (frameCost a Y) = a * Fintype.card ι ∧
      sdp (frameCost a Y) = a * Fintype.card ι ∧
      ∀ X ∈ elliptope, pairing (frameCost a Y) X = a * Fintype.card ι → X = allOnes := by
  let Q := frameCost a Y
  have hJ : (allOnes : Matrix ι ι ℝ) ∈ elliptope :=
    binary_mem_elliptope (x := fun _ => 1) (fun _ => Or.inr rfl)
  have hv : pairing Q allOnes = a * Fintype.card ι := by
    change binaryValue Q (fun _ => 1) = _
    rw [binaryValue_eq_quadratic, quadratic, frameCost_mul_ones hY]
    simp [dotProduct, nsmul_eq_mul, mul_comm]
  have hu (X : Matrix ι ι ℝ) (hX : X ∈ elliptope) : pairing Q X ≤ a * Fintype.card ι := by
    have h := frameCost_upper (Y := Y) (a := a) hX
    have hp := pairing_nonneg (meanComplement_psd (ι := ι)) hX.1
    have hf := pairing_nonneg (frameComplement_psd hY) hX.1
    linarith [mul_nonneg (sub_nonneg.mpr ha.le) hp]
  have hS : sdp Q = a * Fintype.card ι :=
    (sdp_eq_of_upper hJ (fun X hX => (hu X hX).trans_eq hv.symm)).trans hv
  refine ⟨le_antisymm ((opt_le_sdp Q).trans_eq hS) ?_, hS, ?_⟩
  · rw [← hv]
    apply le_csSup
    · exact ⟨sdp Q, fun _ ⟨x, hx, h⟩ => h ▸ pairing_le_sdp Q (binary_mem_elliptope hx)⟩
    · exact ⟨fun _ => 1, fun _ => Or.inr rfl, rfl⟩
  · intro X hX hvX
    have h := frameCost_upper (Y := Y) (a := a) hX
    rw [hvX, sub_self] at h
    have hp := pairing_nonneg (meanComplement_psd (ι := ι)) hX.1
    have hf := pairing_nonneg (frameComplement_psd hY) hX.1
    have hz : pairing (1 - meanProjector) X = 0 := by nlinarith
    have hMX := mul_eq_zero_of_pairing_eq_zero (meanComplement_psd (ι := ι)) hX.1 hz
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hMX
    let PX : Matrix ι ι ℝ := meanProjector * X
    change X = PX at hMX
    have he (i j : ι) : PX i j = PX j j := by
      simp [PX, Matrix.mul_apply, meanProjector]
    ext i j
    calc
      X i j = PX i j := congrFun (congrFun hMX i) j
      _ = PX j j := he i j
      _ = allOnes i j := by
        simpa using (congrFun (congrFun hMX j) j).symm.trans (hX.2 j)

omit [DecidableEq ι] in
/-- The constant column and the k centered columns are independent, even after weighting. -/
theorem frameCost_rank {Y : Matrix ι κ ℝ} (hY : CenteredTight Y) {a : ℝ} (ha : 0 < a) :
    (frameCost a Y).rank = Fintype.card κ + 1 := by
  let n : ℝ := Fintype.card ι
  let k : ℝ := Fintype.card κ
  have hn : 0 < n := card_pos_real ι
  have hk : 0 < k := card_pos_real κ
  let c := Real.sqrt (a / n)
  let d := Real.sqrt (k / n)
  have hc : 0 < c := Real.sqrt_pos.2 (div_pos ha hn)
  have hd : 0 < d := Real.sqrt_pos.2 (div_pos hk hn)
  let W : Matrix ι (Unit ⊕ κ) ℝ := of fun i b => b.elim (fun _ => c) (fun j => d * Y i j)
  have hgram : gram W = frameCost a Y := by
    ext i j
    simp only [gram_apply, W, of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_unique, frameCost, meanProjector, frameProjector, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, allOnes_apply, mul_one]
    have hc2 : c * c = a / n := Real.mul_self_sqrt (by positivity)
    have hd2 : d * d = k / n := Real.mul_self_sqrt (by positivity)
    simp_rw [show ∀ b, d * Y i b * (d * Y j b) = (d * d) * (Y i b * Y j b) by
      intro b; ring, ← mul_sum, hc2, hd2]
    change a / n + _ = a * (1 / n) + _
    ring
  have hker (z : Unit ⊕ κ → ℝ) (hz : W *ᵥ z = 0) : z = 0 := by
    let v : κ → ℝ := z ∘ Sum.inr
    have hw (i : ι) : (W *ᵥ z) i = c * z (.inl ()) + d * (Y *ᵥ v) i := by
      simp only [mulVec, dotProduct, W, of_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        Sum.elim_inl, Sum.elim_inr, v, Function.comp_apply, mul_assoc, mul_sum]
    have hv : ∑ i, (Y *ᵥ v) i = 0 := by
      simp only [mulVec, dotProduct]
      rw [sum_comm]
      simp [← sum_mul, hY.centered]
    have hsum : ∑ i, (W *ᵥ z) i = 0 := by simp [hz]
    simp only [hw, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
      hv, mul_zero, add_zero] at hsum
    change n * (c * z (.inl ())) = 0 at hsum
    have hleft : z (.inl ()) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left hn.ne')).resolve_left hc.ne'
    have hYv : Y *ᵥ v = 0 := by
      funext i
      have h := congrFun hz i
      rw [hw, hleft, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left hd.ne'
    have h := congrArg (Yᵀ *ᵥ ·) hYv
    rw [mulVec_mulVec, hY.tight, smul_mulVec, one_mulVec, mulVec_zero] at h
    have hright (j : κ) : z (.inr j) = 0 := by
      have hh : (n / k) * z (.inr j) = 0 := congrFun h j
      exact (mul_eq_zero.mp hh).resolve_left (div_pos hn hk).ne'
    funext b
    cases b with
    | inl u => cases u; exact hleft
    | inr j => exact hright j
  have hinj : Function.Injective W.mulVec := by
    intro u v huv
    exact sub_eq_zero.mp (hker (u - v) (by simp [mulVec_sub, huv]))
  rw [← hgram, gram, Matrix.rank_self_mul_transpose, Matrix.rank,
    LinearMap.finrank_range_of_inj (f := W.mulVecLin) hinj, Module.finrank_fintype_fun_eq_card]
  simp [Fintype.card_sum, Nat.add_comm]

omit [DecidableEq κ] [Nonempty ι] [Nonempty κ] in
/-- The diagonal-shift and rescaling identity in Section 4.1. -/
theorem critical_cost_overlap (Y : Matrix ι κ ℝ)
    (hk : 2 ≤ Fintype.card κ) :
    ((Fintype.card κ : ℝ) - 1) • frameCost ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) Y -
      (Fintype.card κ : ℝ) • (1 : Matrix ι ι ℝ) =
    ((Fintype.card κ : ℝ) - 1) • frameProjector Y +
      (Fintype.card κ : ℝ) • meanProjector - (Fintype.card κ : ℝ) • (1 : Matrix ι ι ℝ) := by
  have hk' : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hk
  have hne : (Fintype.card κ : ℝ) - 1 ≠ 0 := by linarith
  rw [frameCost, smul_add, smul_smul, show ((Fintype.card κ : ℝ) - 1) *
    ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) = Fintype.card κ by field_simp, add_comm]

end
end SharpPSD
