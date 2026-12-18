module

public import SharpPSD.MomentFrame
public import SharpPSD.Tangent

/-! Exact upper curvature and both sharp constants from the finite frame family. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

def rowConstant (b : κ → ℝ) : Matrix ι κ ℝ := of fun _ => b

def constantMode (Y : Matrix ι κ ℝ) (b : κ → ℝ) : Matrix ι κ ℝ :=
  tangentProject Y (rowConstant b)

private theorem cardReal_pos (α : Type*) [Fintype α] [Nonempty α] :
    (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos

omit [DecidableEq ι] [Nonempty ι] [Nonempty κ] in
theorem columnSum_constantMode {Y : Matrix ι κ ℝ} (hY : CenteredTight Y) (b : κ → ℝ)
    (a : κ) :
    ∑ i, constantMode Y b i a =
      ((Fintype.card ι : ℝ) - (Fintype.card ι : ℝ) / Fintype.card κ) * b a := by
  have hs : ∑ i, (∑ j, Y i j * b j) * Y i a = ∑ j, ((Yᵀ * Y) a j) * b j := by
      simp_rw [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [Matrix.mul_apply, sum_mul]
      apply sum_congr rfl
      intro i _
      simp only [transpose_apply]
      ring
  simp only [constantMode, tangentProject_apply, rowInner, rowConstant, of_apply,
    sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hs]
  simp [hY.tight, Matrix.one_apply, ite_mul, mul_ite, sub_mul]

omit [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] in
theorem transpose_mul_constantMode {Y : Matrix ι κ ℝ}
    (hcenter : ∀ j, ∑ i, Y i j = 0) (h3 : ThirdMoment Y) (b : κ → ℝ) :
    Yᵀ * constantMode Y b = 0 := by
  ext a c
  simp only [Matrix.mul_apply, transpose_apply, constantMode, tangentProject_apply, rowConstant,
    of_apply, mul_sub, sum_sub_distrib, ← sum_mul, hcenter, zero_mul, Matrix.zero_apply,
    zero_sub, neg_eq_zero]
  simp only [rowInner, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  calc
    _ = (∑ i, Y i a * Y i j * Y i c) * b j := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      change Y i a * (Y i j * b j * Y i c) = _
      ring
    _ = 0 := by rw [h3 a j c, zero_mul]

omit [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] [Fintype κ] in
theorem meanProjector_mul (V : Matrix ι κ ℝ) :
    (meanProjector : Matrix ι ι ℝ) * V =
      rowConstant (fun j => (1 / (Fintype.card ι : ℝ)) * ∑ i, V i j) := by
  ext i j
  simp [meanProjector, rowConstant, Matrix.mul_apply, ← mul_sum]

omit [DecidableEq ι] [Nonempty κ] in
private theorem meanProjector_constantMode {Y : Matrix ι κ ℝ} (hY : CenteredTight Y)
    (b : κ → ℝ) :
    (meanProjector : Matrix ι ι ℝ) * constantMode Y b =
      (1 - (1 / (Fintype.card κ : ℝ))) • rowConstant b := by
  rw [meanProjector_mul]
  have hn := (cardReal_pos ι).ne'
  ext i j
  simp only [rowConstant, of_apply, columnSum_constantMode hY, Matrix.smul_apply, smul_eq_mul]
  field_simp

omit [Nonempty κ] in
theorem projected_action_constant {Y : Matrix ι κ ℝ} (hY : CenteredTight Y)
    (h3 : ThirdMoment Y) (a : ℝ) (b : κ → ℝ) :
    tangentProject Y ((frameCost a Y - 1) * constantMode Y b) =
      (a * (1 - 1/(Fintype.card κ : ℝ)) - 1) • constantMode Y b := by
  have hzero : frameProjector Y * constantMode Y b = 0 := by
    rw [frameProjector, gram, Matrix.smul_mul, Matrix.mul_assoc,
      transpose_mul_constantMode hY.centered h3, Matrix.mul_zero, smul_zero]
  have hfix : tangentProject Y (constantMode Y b) = constantMode Y b :=
    tangentProject_eq_of_tangent (tangentProject_tangent hY.feasible _)
  simp only [Matrix.sub_mul, Matrix.one_mul, frameCost, Matrix.add_mul, Matrix.smul_mul, hzero,
    add_zero, meanProjector_constantMode hY, tangentProject_sub, tangentProject_smul,
    hfix, smul_smul]
  rw [sub_smul, one_smul]
  rfl

omit [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] in
theorem pairing_constant_of_zero_sum (b : κ → ℝ) {V : Matrix ι κ ℝ}
    (hv : ∀ j, ∑ i, V i j = 0) : pairing V (rowConstant b) = 0 := by
  simp only [pairing, rowConstant, of_apply]
  rw [sum_comm]
  simp [← sum_mul, hv]

private theorem frame_hessian_form {Y : Matrix ι κ ℝ} (hY : CenteredTight Y)
    (a : ℝ) (V : Matrix ι κ ℝ) :
    hessianForm (frameCost a Y) Y V = 2 * pairing V ((frameCost a Y - 1) * V) := by
  rw [hessianForm, pairing_mul_right, slack, frameCost_multiplier hY, diagonal_one,
    pairing_sub_left, pairing_sub_left]
  ring

private theorem quadratic_nonpos_zero_sum {Y : Matrix ι κ ℝ} (hY : CenteredTight Y)
    (a : ℝ) {V : Matrix ι κ ℝ} (hv : ∀ j, ∑ i, V i j = 0) :
    pairing V ((frameCost a Y - 1) * V) ≤ 0 := by
  have hM : (meanProjector : Matrix ι ι ℝ) * V = 0 := by
    rw [meanProjector_mul]
    ext i j
    simp [rowConstant, hv]
  have hp := pairing_nonneg (frameComplement_psd hY) (gram_psd V)
  rw [← pairing_mul_right] at hp
  simp only [Matrix.sub_mul, Matrix.one_mul, hM, sub_zero] at hp
  simp only [frameCost, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul,
    hM, smul_zero, zero_add, Matrix.one_mul]
  rw [← neg_sub V, ← neg_one_smul ℝ, pairing_smul_right]
  linarith

/-- The constant mode realizes the largest curvature when that curvature is nonnegative. -/
theorem frame_max_curvature {Y : Matrix ι κ ℝ} (hY : CenteredTight Y) (h3 : ThirdMoment Y)
    (hk : 2 ≤ Fintype.card κ) {a : ℝ}
    (hEll : 0 ≤ a * (1 - 1 / (Fintype.card κ : ℝ)) - 1) :
    let ell := a * (1 - 1 / (Fintype.card κ : ℝ)) - 1
    ConcaveAt (frameCost a Y) Y (2*ell) ∧
      ∃ C : Matrix ι κ ℝ, Tangent Y C ∧ C ≠ 0 ∧
        hessianAction (frameCost a Y) Y C = (2*ell) • C := by
  dsimp
  let ell := a * (1 - 1 / (Fintype.card κ : ℝ)) - 1
  let A := frameCost a Y - 1
  let n : ℝ := Fintype.card ι
  let k : ℝ := Fintype.card κ
  have hn : 0 < n := cardReal_pos ι
  have hk2 : 2 ≤ k := by change (2 : ℝ) ≤ Fintype.card κ; exact_mod_cast hk
  have hk0 : 0 < k := by linarith
  have hnρ : 0 < n - n/k := by
    rw [sub_pos, div_lt_iff₀ hk0]
    nlinarith
  have hrho : 0 ≤ 1 - 1/k := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hk0]
    linarith
  have ha : 0 ≤ a := by
    by_contra! h
    have hp := mul_nonpos_of_nonpos_of_nonneg h.le hrho
    change 0 ≤ a * (1 - 1/k) - 1 at hEll
    linarith
  have hA : A.IsHermitian := (frameCost_psd ha Y).isHermitian.sub isHermitian_one
  constructor
  · intro V hV
    let b : κ → ℝ := fun j => (∑ i, V i j)/(n - n/k)
    let C := constantMode Y b
    let W := V-C
    have hC : Tangent Y C := tangentProject_tangent hY.feasible _
    have hW : Tangent Y W := tangent_sub hV hC
    have hsum (j : κ) : ∑ i, W i j = 0 := by
      simp only [W, Matrix.sub_apply, sum_sub_distrib, C, columnSum_constantMode hY]
      change ∑ i, V i j - (n - n/k) * ((∑ i, V i j)/(n - n/k)) = 0
      rw [mul_comm (n - n/k), div_mul_cancel₀ _ hnρ.ne', sub_self]
    have horth : pairing W C = 0 := by
      change pairing W (tangentProject Y (rowConstant b)) = 0
      rw [pairing_tangentProject hW]
      exact pairing_constant_of_zero_sum b hsum
    have heq (M : Matrix ι κ ℝ) (hM : Tangent Y M) :
        pairing M (A*C) = ell * pairing M C := by
      change pairing M ((frameCost a Y - 1) * constantMode Y b) = _
      rw [← pairing_tangentProject hM (A*C), projected_action_constant hY h3, pairing_smul_right]
    have hWC : pairing W (A*C) = 0 := by rw [heq W hW, horth, mul_zero]
    have hCW : pairing C (A*W) = 0 := by rwa [pairing_mul_swap hA]
    have hsumV : C + W = V := by dsimp [W]; abel
    have hv : pairing V (A*V) = ell * pairing C C + pairing W (A*W) := by
      rw [← hsumV, Matrix.mul_add, pairing_add_left, pairing_add_right, pairing_add_right,
        heq C hC, hCW, hWC, add_zero, zero_add]
    have hnV : pairing V V = pairing C C + pairing W W := by
      rw [← hsumV, pairing_add_left, pairing_add_right, pairing_add_right,
        pairing_comm C W, horth, add_zero, zero_add]
    rw [frame_hessian_form hY]
    change 2 * pairing V (A*V) ≤ 2*ell * pairing V V
    rw [hv, hnV]
    have hw := quadratic_nonpos_zero_sum hY a hsum
    have hprod := mul_nonneg hEll (pairing_nonneg_self W)
    change 0 ≤ ell * pairing W W at hprod
    change pairing W (A*W) ≤ 0 at hw
    nlinarith only [hw, hprod]
  · let C := constantMode Y (fun _ => 1)
    have hC : Tangent Y C := tangentProject_tangent hY.feasible _
    refine ⟨C, hC, ?_, ?_⟩
    · intro hc
      let j : κ := Classical.choice ‹Nonempty κ›
      have h := columnSum_constantMode hY (fun _ => 1) j
      change ∑ i, C i j = (n - n/k) * 1 at h
      simp [hc] at h
      exact hnρ.ne' h.symm
    · have hs : slack (frameCost a Y) Y = -A := by
        simp [A, slack, frameCost_multiplier hY]
      rw [hessianAction, hs, Matrix.neg_mul, ← neg_one_smul ℝ (A*C), tangentProject_smul, smul_smul]
      change _ • tangentProject Y ((frameCost a Y - 1) * constantMode Y (fun _ => 1)) = _
      rw [projected_action_constant hY h3, smul_smul]
      norm_num [C]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty κ] in
/-- The finite equality witnesses of Theorem 4.2 at every nonnegative tolerance. -/
theorem curvature_equality_witness (hk : 2 ≤ Fintype.card κ) {τ : ℝ} (hτ : 0 ≤ τ) :
    let Y := momentFrame κ
    let n : ℝ := Fintype.card (MomentRows κ)
    let k : ℝ := Fintype.card κ
    ∃ a : ℝ, 1 < a ∧ (frameCost a Y).PosSemidef ∧
      (frameCost a Y).rank = Fintype.card κ + 1 ∧
      Feasible Y ∧ Stationary (frameCost a Y) Y ∧ ConcaveAt (frameCost a Y) Y τ ∧
      (∃ C, Tangent Y C ∧ C ≠ 0 ∧ hessianAction (frameCost a Y) Y C = τ • C) ∧
      opt (frameCost a Y) = a*n ∧ sdp (frameCost a Y) = a*n ∧
      objective (frameCost a Y) Y = n ∧
      ((k - 1) / k) * sdp (frameCost a Y) - n*τ/2 = objective (frameCost a Y) Y := by
  dsimp
  have hkp : 0 < Fintype.card κ := by omega
  have : Nonempty κ := Fintype.card_pos_iff.mp hkp
  have : Nonempty (MomentRows κ) := Fintype.card_pos_iff.mp (by rw [momentRows_card]; positivity)
  let k : ℝ := Fintype.card κ
  let n : ℝ := Fintype.card (MomentRows κ)
  let Y := momentFrame κ
  let a := k/(k-1)*(1+τ/2)
  have hk2 : 2 ≤ k := by change (2 : ℝ) ≤ Fintype.card κ; exact_mod_cast hk
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have ha : 1 < a := by
    change 1 < k/(k-1)*(1+τ/2)
    rw [div_mul_eq_mul_div, lt_div_iff₀ hk1]
    nlinarith only [hτ, hk2, mul_nonneg hk0.le hτ]
  have he : a * (1 - 1/k) - 1 = τ/2 := by
    dsimp [a]
    field_simp
    ring
  have hb : 2 * (a * (1 - 1/k) - 1) = τ := by rw [he]; ring
  have hY := momentFrame_tight hkp
  have hmax := frame_max_curvature hY (momentFrame_third (κ := κ)) hk (by
    change 0 ≤ a * (1 - 1/k) - 1
    rw [he]
    positivity)
  dsimp only at hmax
  change 2 * (a * (1 - 1/(Fintype.card κ : ℝ)) - 1) = τ at hb
  rw [hb] at hmax
  obtain ⟨hopt, hsdp, _⟩ := frameCost_optima hY ha
  refine ⟨a, ha, frameCost_psd (by linarith) Y, frameCost_rank hY (by linarith),
    hY.feasible, frameCost_stationary hY a, hmax.1, hmax.2, hopt, hsdp, frameCost_value hY a, ?_⟩
  rw [hsdp, frameCost_value hY a]
  change ((k-1)/k) * (a*n) - n*τ/2 = n
  dsimp [a]
  field_simp
  ring

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty κ] in
theorem no_larger_multiplicative_constant (hk : 2 ≤ Fintype.card κ) {c : ℝ}
    (hc : ((Fintype.card κ : ℝ) - 1) / Fintype.card κ < c) :
    ∃ Q : Matrix (MomentRows κ) (MomentRows κ) ℝ,
      Q.PosSemidef ∧ SecondOrder Q (momentFrame κ) ∧
        objective Q (momentFrame κ) < c * sdp Q := by
  obtain ⟨a, ha, hp, _, _, hst, hcv, _, _, hs, _, he⟩ := curvature_equality_witness hk (τ := 0) le_rfl
  refine ⟨frameCost a (momentFrame κ), hp, ⟨hst, hcv⟩, ?_⟩
  have hn : (0 : ℝ) < (Fintype.card (MomentRows κ) : ℝ) := by
    rw [momentRows_card]
    exact_mod_cast (show 0 < Fintype.card κ * (Fintype.card κ + 2) * 2 ^ Fintype.card κ by positivity)
  have hs' : 0 < sdp (frameCost a (momentFrame κ)) := hs ▸ mul_pos (by linarith) hn
  simp only [mul_zero, zero_div, sub_zero] at he
  rw [← he]
  exact mul_lt_mul_of_pos_right hc hs'

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty κ] in
theorem no_smaller_additive_constant (hk : 2 ≤ Fintype.card κ) {c : ℝ} (hc : c < 1/2) :
    ∃ Q : Matrix (MomentRows κ) (MomentRows κ) ℝ,
      Q.PosSemidef ∧ ConcaveAt Q (momentFrame κ) 1 ∧
        objective Q (momentFrame κ) <
          ((Fintype.card κ : ℝ) - 1) / Fintype.card κ * sdp Q -
            c * (Fintype.card (MomentRows κ) : ℝ) := by
  obtain ⟨a, _, hp, _, _, _, hcv, _, _, _, _, he⟩ := curvature_equality_witness hk zero_le_one
  refine ⟨frameCost a (momentFrame κ), hp, hcv, ?_⟩
  have hn : (0 : ℝ) < (Fintype.card (MomentRows κ) : ℝ) := by
    rw [momentRows_card]
    exact_mod_cast (show 0 < Fintype.card κ * (Fintype.card κ + 2) * 2 ^ Fintype.card κ by positivity)
  rw [← he, mul_one]
  nlinarith only [mul_lt_mul_of_pos_right hc hn]

end
end SharpPSD
