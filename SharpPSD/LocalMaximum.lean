module

public import SharpPSD.Orbit
public import SharpPSD.Curvature

/-! A negative transverse Hessian implies a genuine strict local maximum
in the relative topology on the product of spheres. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def StrictLocalMaxModulo (Q : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) : Prop :=
  Feasible Y ∧ ∃ U : Set (Matrix ι κ ℝ), IsOpen U ∧ Y ∈ U ∧
    ∀ W ∈ U, Feasible W → objective Q Y ≤ objective Q W →
      Orbit Y W ∧ objective Q W = objective Q Y

private def tangentDefect (Y V : Matrix ι κ ℝ) : ℝ := ∑ i, |rowInner Y V i|

omit [DecidableEq ι] [DecidableEq κ] in
private theorem defect_eq_zero_iff {Y V : Matrix ι κ ℝ} :
    tangentDefect Y V = 0 ↔ Tangent Y V := by
  constructor
  · intro h i
    have hi := single_le_sum (f := fun j => |rowInner Y V j|)
      (fun j _ => abs_nonneg _) (mem_univ i)
    change |rowInner Y V i| ≤ tangentDefect Y V at hi
    rw [h] at hi
    exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
  · intro h
    have hh (i : ι) : rowInner Y V i = 0 := h i
    simp [tangentDefect, hh]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem frobeniusSphere_compact :
    IsCompact {V : Matrix ι κ ℝ | pairing V V = 1} := by
  have hc : IsClosed {V : Matrix ι κ ℝ | pairing V V = 1} :=
    isClosed_eq (by unfold pairing; fun_prop) continuous_const
  let box : Set (Matrix ι κ ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset hc ?_
  intro V hv i _ a _
  have houter := single_le_sum (f := fun i => ∑ j, V i j * V i j)
    (fun i _ => sum_nonneg fun j _ => mul_self_nonneg (V i j)) (mem_univ i)
  have hinner := single_le_sum (f := fun j => V i j * V i j) (fun j _ => mul_self_nonneg (V i j))
    (mem_univ a)
  have hle : V i a * V i a ≤ 1 := (show pairing V V = 1 from hv) ▸ hinner.trans houter
  exact ⟨by nlinarith, by nlinarith⟩

omit [DecidableEq κ] in
private theorem transverse_defect_bound {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hstrict : ∀ V ≠ 0, Tangent Y V → RotationNormal Y V → hessianForm Q Y V < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V, pairing V V = 1 → RotationNormal Y V →
      0 ≤ hessianForm Q Y V → δ ≤ tangentDefect Y V := by
  let B : Set (Matrix ι κ ℝ) := {V | pairing V V = 1 ∧ RotationNormal Y V ∧ 0 ≤ hessianForm Q Y V}
  have hnorm : IsClosed {V : Matrix ι κ ℝ | RotationNormal Y V} := by
    have hset : {V : Matrix ι κ ℝ | RotationNormal Y V} =
        ⋂ (R : Matrix κ κ ℝ) (_ : Rᵀ = -R), {V | pairing V (Y*R) = 0} := by
      ext V
      simp [RotationNormal]
    rw [hset]
    exact isClosed_iInter fun R => isClosed_iInter fun _ =>
      isClosed_eq (by unfold pairing; fun_prop) continuous_const
  have hform : IsClosed {V : Matrix ι κ ℝ | 0 ≤ hessianForm Q Y V} :=
    isClosed_le continuous_const (by
      show Continuous (fun V : Matrix ι κ ℝ => hessianForm Q Y V)
      simp only [hessianForm, pairing, gram_apply]
      fun_prop)
  have hcB : IsCompact B :=
    frobeniusSphere_compact.inter_right (hnorm.inter hform)
  by_cases hn : B.Nonempty
  · have hc : Continuous (tangentDefect Y) := by
      unfold tangentDefect rowInner
      fun_prop
    obtain ⟨V, hV, hmin⟩ := hcB.exists_isMinOn hn hc.continuousOn
    have hU : V ≠ 0 := by
      intro hv
      have h := hV.1
      rw [hv, pairing_zero_right] at h
      norm_num at h
    have hpos : 0 < tangentDefect Y V := by
      have hnonneg : 0 ≤ tangentDefect Y V := sum_nonneg fun _ _ => abs_nonneg _
      by_contra! h
      have he := le_antisymm h hnonneg
      exact (hstrict V hU (defect_eq_zero_iff.mp he) hV.2.1).not_ge hV.2.2
    exact ⟨_, hpos, fun W hW hN hh => hmin (show W ∈ B from ⟨hW, hN, hh⟩)⟩
  · exact ⟨1, one_pos, fun V hv hnrm hf => (hn ⟨V, hv, hnrm, hf⟩).elim⟩

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
private theorem row_chord {Y W : Matrix ι κ ℝ} (hY : Feasible Y) (hW : Feasible W) (i : ι) :
    rowInner Y (W-Y) i = -(gram (W-Y) i i)/2 := by
  have h (a : κ) : (W-Y) i a * (W-Y) i a =
      W i a * W i a - 2 * (Y i a * W i a) + Y i a * Y i a := by
    simp only [Matrix.sub_apply]
    ring
  have hy : ∑ a, Y i a * Y i a = 1 := hY i
  have hw : ∑ a, W i a * W i a = 1 := hW i
  rw [gram_apply]
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hw, hy]
  simp only [rowInner, Matrix.sub_apply, mul_sub, sum_sub_distrib, hy]
  ring

omit [DecidableEq ι] [DecidableEq κ] in
private theorem normSq_smul (c : ℝ) (V : Matrix ι κ ℝ) :
    pairing (c • V) (c • V) = c^2 * pairing V V := by
  rw [pairing_smul_right, pairing_comm (c • V) V, pairing_smul_right]
  ring

omit [DecidableEq ι] [DecidableEq κ] in
private theorem defect_chord_normalized {Y W : Matrix ι κ ℝ}
    (hY : Feasible Y) (hW : Feasible W) {c : ℝ} (hc : 0 ≤ c) :
    tangentDefect Y (c • (W-Y)) = c * pairing (W-Y) (W-Y)/2 := by
  have he (i : ι) : rowInner Y (c • (W-Y)) i = c * rowInner Y (W-Y) i := by
    simp only [rowInner, Matrix.smul_apply, smul_eq_mul, mul_left_comm (Y i _) c, ← mul_sum]
  have hg (i : ι) : 0 ≤ gram (W-Y) i i := (gram_psd (W-Y)).diag_nonneg
  have h (i : ι) : |rowInner Y (c • (W-Y)) i| = c * gram (W-Y) i i /2 := by
    rw [he, row_chord hY hW, abs_mul, abs_of_nonneg hc,
      abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hg i)) (by norm_num))]
    ring
  simp only [tangentDefect, h, ← sum_div, ← mul_sum, ← normSq_eq_sum_gram_diag]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem normSq_chord {Y W : Matrix ι κ ℝ} (hY : Feasible Y) (hW : Feasible W) :
    pairing (W-Y) (W-Y) = 2*(Fintype.card ι : ℝ) - 2*pairing Y W := by
  have hy (i : ι) : gram Y i i = 1 := hY i
  have hw (i : ι) : gram W i i = 1 := hW i
  rw [pairing_sub_left, pairing_sub_right, pairing_sub_right, pairing_comm W Y,
    normSq_eq_sum_gram_diag W, normSq_eq_sum_gram_diag Y]
  simp only [hw, hy, sum_const, card_univ, nsmul_eq_mul, mul_one]
  ring

omit [DecidableEq κ] in
theorem stationary_chord_gap {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian)
    {Y W : Matrix ι κ ℝ} (hW : Feasible W) (hs : Stationary Q Y) :
    hessianForm Q Y (W-Y) = 2 * (objective Q W - objective Q Y) := by
  have hA : (slack Q Y).IsHermitian :=
    (isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)).sub hQ
  have hzero : (slack Q Y) * Y = 0 := hs
  have hY0 : pairing Y ((slack Q Y) * W) = 0 := by
    rw [pairing_mul_swap hA, hzero, pairing_zero_right]
  have hl : pairing (slack Q Y) (gram (W-Y)) = pairing (slack Q Y) (gram W) := by
    rw [← pairing_mul_right, ← pairing_mul_right, Matrix.mul_sub, hzero, sub_zero,
      pairing_sub_left, hY0, sub_zero]
  have hw (i : ι) : gram W i i = 1 := hW i
  rw [hessianForm, hl, slack, pairing_sub_left, pairing_diagonal]
  simp only [hw, mul_one, sum_multiplier]
  change -2 * (objective Q Y - objective Q W) = _
  ring

omit [DecidableEq κ] in
private theorem hessianForm_smul (Q : Matrix ι ι ℝ) (Y V : Matrix ι κ ℝ) (c : ℝ) :
    hessianForm Q Y (c • V) = c^2 * hessianForm Q Y V := by
  simp only [hessianForm, ← pairing_mul_right, Matrix.mul_smul, pairing_smul_right,
    pairing_comm (c • V), ← mul_assoc]
  rw [pairing_comm (c • (slack Q Y * V)) V, pairing_smul_right]
  ring

theorem strict_of_negative_transverse {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.IsHermitian) (hY : Feasible Y) (hstat : Stationary Q Y)
    (hneg : ∀ V ≠ 0, Tangent Y V → RotationNormal Y V → hessianForm Q Y V < 0) :
    StrictLocalMaxModulo Q Y := by
  obtain ⟨δ, hδ, hD⟩ := transverse_defect_bound hneg
  let U : Set (Matrix ι κ ℝ) := {W | pairing (W-Y) (W-Y) < (2*δ)^2}
  have hU : IsOpen U := isOpen_lt (by unfold pairing; fun_prop) continuous_const
  have hmem : Y ∈ U := by
    change pairing (Y-Y) (Y-Y) < (2*δ)^2
    rw [sub_self, pairing_zero_right]
    positivity
  refine ⟨hY, U, hU, hmem, ?_⟩
  intro W hWmem hW hval
  obtain ⟨O, hO, hpair, hN⟩ := orthogonal_alignment Y W
  let Z := W*O
  let V := Z-Y
  have hZ : Feasible Z := feasible_mul_orthogonal hW hO
  have hvalue : objective Q Z = objective Q W := by
    simp only [Z, objective, gram_mul_orthogonal W hO]
  have hsmall : pairing V V < (2*δ)^2 := by
    change pairing (W-Y) (W-Y) < (2*δ)^2 at hWmem
    rw [normSq_chord hY hW] at hWmem
    change pairing (Z-Y) (Z-Y) < _
    rw [normSq_chord hY hZ]
    change pairing Y W ≤ pairing Y Z at hpair
    linarith
  have hform : 0 ≤ hessianForm Q Y V := by
    change 0 ≤ hessianForm Q Y (Z-Y)
    rw [stationary_chord_gap hQ hZ hstat, hvalue]
    linarith
  have hv : V = 0 := by
    by_contra hne
    have hp : 0 < pairing V V :=
      lt_of_le_of_ne (pairing_nonneg_self V) (Ne.symm ((pairing_self_eq_zero V).not.mpr hne))
    let r := Real.sqrt (pairing V V)
    have hr : 0 < r := Real.sqrt_pos.mpr hp
    have hr2 : r^2 = pairing V V := Real.sq_sqrt hp.le
    let A := r⁻¹ • V
    have hA1 : pairing A A = 1 := by
      change pairing (r⁻¹ • V) (r⁻¹ • V) = 1
      rw [normSq_smul, ← hr2, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
    have hAN : RotationNormal Y A := by
      intro R hR
      change pairing (r⁻¹ • V) (Y*R) = 0
      rw [pairing_comm, pairing_smul_right, pairing_comm (Y*R), hN R hR, mul_zero]
    have hAf : 0 ≤ hessianForm Q Y A := by
      change 0 ≤ hessianForm Q Y (r⁻¹ • V)
      rw [hessianForm_smul]
      exact mul_nonneg (sq_nonneg _) hform
    have hlower := hD A hA1 hAN hAf
    change δ ≤ tangentDefect Y (r⁻¹ • (Z-Y)) at hlower
    rw [defect_chord_normalized hY hZ (inv_nonneg.mpr hr.le)] at hlower
    change δ ≤ r⁻¹ * pairing V V /2 at hlower
    rw [← hr2, pow_two, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at hlower
    rw [← hr2] at hsmall
    nlinarith
  have hz : Z = Y := sub_eq_zero.mp hv
  have hO' : O*Oᵀ = 1 := mul_eq_one_comm.mp hO
  refine ⟨⟨Oᵀ, ?_, ?_⟩, hvalue.symm.trans (congrArg (objective Q) hz)⟩
  · simpa [rightOrthogonal] using hO'
  · rw [← hz]
    change W = (W*O)*Oᵀ
    rw [Matrix.mul_assoc, hO', Matrix.mul_one]

variable [Nonempty ι] [Nonempty κ]

theorem frame_negative_transverse {Y : Matrix ι κ ℝ} (hY : CenteredTight Y)
    (h3 : ThirdMoment Y) (h4 : FourthMoment Y) (hk : 2 ≤ Fintype.card κ)
    {a : ℝ} (ha : a < (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ)-1))
    {V : Matrix ι κ ℝ} (hV : Tangent Y V) (hN : RotationNormal Y V) (hne : V ≠ 0) :
    hessianForm (frameCost a Y) Y V < 0 := by
  obtain ⟨b, R, S, Z, hR, hS, htr, hZT, hZsum, hZcross, hdec⟩ :=
    tangent_mode_decomposition hY h3 h4 hk hV
  let C := constantMode Y b
  let L := Y*R
  let A := symmetricMode Y S
  let k : ℝ := Fintype.card κ
  let c := 2*(a*(k-1)/k-1)
  let s := -4/(k+2)
  have hC : Tangent Y C := tangentProject_tangent hY.feasible _
  have hL : Tangent Y L := rotationMode_tangent Y hR
  have hA : Tangent Y A := tangentProject_tangent hY.feasible _
  have hk2 : 2 ≤ k := by change (2:ℝ) ≤ Fintype.card κ; exact_mod_cast hk
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hc : c < 0 := by
    change a < k/(k-1) at ha
    have h := (lt_div_iff₀ hk1).mp ha
    have hh : a*(k-1)/k < 1 := (div_lt_iff₀ hk0).2 (by simpa using h)
    dsimp [c]
    linarith
  have hs : s < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hLC : pairing L C = 0 := constant_mode_orthogonal hL (columnSum_rotationMode hY.centered R) b
  have hAC : pairing A C = 0 :=
    constant_mode_orthogonal hA (columnSum_symmetricMode hY.centered h3 S) b
  have hZC : pairing Z C = 0 := constant_mode_orthogonal hZT hZsum b
  have hLA : pairing L A = 0 := rotation_symmetric_orthogonal hY hR hS
  have hZL : pairing Z L = 0 := linear_mode_orthogonal hZcross R
  have hZA : pairing Z A = 0 := by
    change pairing Z (tangentProject Y (Y*S)) = 0
    rw [pairing_tangentProject hZT]
    exact linear_mode_orthogonal hZcross S
  change V = C + L + A + Z at hdec
  have hVC : pairing V C = pairing C C := by
    rw [hdec]
    simp only [pairing_add_left, hLC, hAC, hZC, add_zero]
  have hVA : pairing V A = pairing A A := by
    rw [hdec]
    simp only [pairing_add_left, pairing_comm C A, hAC, hLA, hZA, add_zero, zero_add]
  have hVZ : pairing V Z = pairing Z Z := by
    rw [hdec]
    simp only [pairing_add_left, pairing_comm C Z, pairing_comm L Z, pairing_comm A Z,
      hZC, hZL, hZA, zero_add]
  have hL0 : L = 0 := by
    have h : pairing V L = 0 := hN R hR
    rw [hdec] at h
    simp only [pairing_add_left, pairing_comm C L, pairing_comm A L, hLC, hLA, hZL,
      add_zero, zero_add] at h
    exact (pairing_self_eq_zero L).mp h
  let Q := frameCost a Y
  have hact : hessianAction Q Y V = c • C + 0 + s • A + (-2:ℝ) • Z := by
    rw [hdec]
    simp only [Q, C, L, A, hessianAction_add, hessian_constant_mode hY h3,
      hessian_rotation_mode hY a hR, hessian_symmetric_mode hY h3 h4 a hS htr,
      hessian_zero_moment_mode hY a hZT hZsum hZcross]
    rfl
  change hessianForm Q Y V < 0
  rw [← hessianAction_form hV, hact]
  simp only [pairing_add_right, pairing_smul_right, add_zero, hVC, hVA, hVZ]
  by_contra! h
  have hC' := mul_nonpos_of_nonpos_of_nonneg hc.le (pairing_nonneg_self C)
  have hA' := mul_nonpos_of_nonpos_of_nonneg hs.le (pairing_nonneg_self A)
  have hZ' := mul_nonpos_of_nonpos_of_nonneg (show (-2:ℝ) ≤ 0 by norm_num) (pairing_nonneg_self Z)
  have hcc : c * pairing C C = 0 := by linarith
  have haa : s * pairing A A = 0 := by linarith
  have hzz : (-2:ℝ) * pairing Z Z = 0 := by linarith
  have eC : C = 0 := (pairing_self_eq_zero C).mp ((mul_eq_zero.mp hcc).resolve_left hc.ne)
  have eA : A = 0 := (pairing_self_eq_zero A).mp ((mul_eq_zero.mp haa).resolve_left hs.ne)
  have eZ : Z = 0 := (pairing_self_eq_zero Z).mp ((mul_eq_zero.mp hzz).resolve_left (by norm_num))
  exact hne (by simpa [eC, hL0, eA, eZ] using hdec)

/-- The subcritical instances are genuine nonglobal local maxima, strict modulo
the orthogonal orbit, and have the ratio in Theorem 4.2(1). -/
theorem frame_strict_local_maximum {Y : Matrix ι κ ℝ} (hY : CenteredTight Y)
    (h3 : ThirdMoment Y) (h4 : FourthMoment Y) (hk : 2 ≤ Fintype.card κ)
    {a : ℝ} (ha : 1 < a) (hc : a < (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ)-1)) :
    StrictLocalMaxModulo (frameCost a Y) Y ∧
      objective (frameCost a Y) Y < sdp (frameCost a Y) ∧
      objective (frameCost a Y) Y / sdp (frameCost a Y) = 1/a ∧
      objective (frameCost a Y) Y / opt (frameCost a Y) = 1/a := by
  have hpsd := frameCost_psd (show 0 ≤ a by linarith) Y
  have hlocal := strict_of_negative_transverse hpsd.isHermitian hY.feasible
    (frameCost_stationary hY a) (fun V hne ht hn => frame_negative_transverse hY h3 h4 hk hc ht hn hne)
  have hv := frameCost_value hY a
  obtain ⟨hopt, hsdp, _⟩ := frameCost_optima hY ha
  refine ⟨hlocal, ?_, ?_, ?_⟩
  · rw [hv, hsdp]
    have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    simpa using mul_lt_mul_of_pos_right ha hn
  · rw [hv, hsdp]
    have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    field_simp
  · rw [hv, hopt]
    have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    field_simp

omit [Nonempty κ] in
/-- The all-ones SDP optimum also has a width-k factor with strictly higher value. -/
theorem frame_nonglobal_factor {Y : Matrix ι κ ℝ} (hY : CenteredTight Y)
    (hk : 2 ≤ Fintype.card κ) {a : ℝ} (ha : 1 < a) :
    ∃ W : Matrix ι κ ℝ, Feasible W ∧ objective (frameCost a Y) W = sdp (frameCost a Y) ∧
      objective (frameCost a Y) Y < objective (frameCost a Y) W := by
  have hkp : 0 < Fintype.card κ := by omega
  have : Nonempty κ := Fintype.card_pos_iff.mp hkp
  let j : κ := Classical.choice ‹Nonempty κ›
  let W : Matrix ι κ ℝ := rowConstant (Pi.single j 1)
  have hgram : gram W = allOnes := by
    ext i l
    simp [W, rowConstant, Pi.single_apply, mul_ite]
  have hW : Feasible W := by intro i; rw [hgram, allOnes_apply]
  obtain ⟨_, hs, _⟩ := frameCost_optima hY ha
  have hv : objective (frameCost a Y) W = sdp (frameCost a Y) := by
    rw [objective, hgram]
    have hQe : frameCost a Y *ᵥ (fun _ => 1) = fun _ => a :=
      frameCost_mul_ones hY a
    change binaryValue (frameCost a Y) (fun _ => 1) = _
    rw [binaryValue_eq_quadratic, quadratic, hQe, hs]
    simp [dotProduct, nsmul_eq_mul, mul_comm]
  refine ⟨W, hW, hv, ?_⟩
  rw [hv, frameCost_value hY, hs]
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  simpa using mul_lt_mul_of_pos_right ha hn

end
end SharpPSD
