module

public import SharpPSD.Geodesic
public import SharpPSD.Certificate

/-! Proposition 3.3. Summing over ordered pairs of coordinates avoids the
choice of an ordering of the columns. Contracting the resulting normal
fields recovers (k-2) times the gradient residual. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Q : Matrix ι ι ℝ} {Y V : Matrix ι κ ℝ}

omit [DecidableEq κ] in
private theorem tangent_form_nonneg (hc : ConcaveAt Q Y 0) (hv : Tangent Y V) :
    0 ≤ pairing V (slack Q Y * V) := by
  rw [pairing_mul_right]
  have h := hc V hv
  rw [hessianForm, zero_mul] at h
  linarith

omit [DecidableEq κ] in
/-- Under a nonpositive Hessian bound, a null direction lies in the kernel
of the projected Hessian. -/
theorem zero_curvature_kernel (hQ : Q.IsHermitian) (hY : Feasible Y)
    (hc : ConcaveAt Q Y 0) (hv : Tangent Y V)
    (he : pairing V (slack Q Y * V) = 0) :
    tangentProject Y (slack Q Y * V) = 0 := by
  let A := slack Q Y
  let W := tangentProject Y (A * V)
  have hA : A.IsHermitian :=
    (isHermitian_diagonal_of_self_adjoint _ (by ext; simp)).sub hQ
  have hw : Tangent Y W := tangentProject_tangent hY _
  have hm (t : ℝ) : Tangent Y (W - t • V) := by
    apply tangent_sub hw
    intro i
    simp only [Matrix.smul_apply,smul_eq_mul,mul_left_comm (Y i _) t, ← mul_sum,
      hv i,mul_zero]
  have hn (t : ℝ) := tangent_form_nonneg hc (hm t)
  have hs (Z : Matrix ι κ ℝ) (t : ℝ) : pairing (t • V) Z = t * pairing V Z := by
    rw [pairing_comm, pairing_smul_right,pairing_comm]
  have hp : pairing W (A * V) = pairing W W := (pairing_tangentProject hw _).symm
  apply (pairing_self_eq_zero _).mp
  change pairing W W = 0
  by_contra hne
  let t := (pairing W (A * W) + 1) / (2 * pairing W W)
  have h := hn t
  change 0 ≤ pairing (W - t • V) (A * (W - t • V)) at h
  change pairing V (A * V) = 0 at he
  rw [Matrix.mul_sub, Matrix.mul_smul, pairing_sub_left,hs, pairing_sub_right,
    pairing_sub_right,pairing_smul_right,pairing_smul_right,he,pairing_mul_swap hA V W,
    hp] at h
  have ht := (div_mul_cancel₀ (pairing W (A * W) + 1)
    (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hne))
  change t * _ = _ at ht
  linarith

private def spin (Y : Matrix ι κ ℝ) (p q : κ) : Matrix ι κ ℝ :=
  of fun i a => (if q = a then Y i p else 0) - (if p = a then Y i q else 0)

omit [Fintype ι] [DecidableEq ι] in
private theorem spin_inner (Y R : Matrix ι κ ℝ) (p q : κ) (i : ι) :
    rowInner Y (spin R p q) i = Y i q * R i p - Y i p * R i q := by
  simp [rowInner,spin,mul_sub,mul_ite,sum_sub_distrib]

omit [Fintype ι] [DecidableEq ι] in
private theorem spin_tangent (Y : Matrix ι κ ℝ) (p q : κ) : Tangent Y (spin Y p q) := by
  intro i
  change rowInner Y (spin Y p q) i = 0
  rw [spin_inner,mul_comm,sub_self]

omit [Fintype κ] [DecidableEq ι] in
private theorem mul_spin (A : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) (p q : κ) :
    A * spin Y p q = spin (A * Y) p q := by
  ext i a
  by_cases hp : p = a <;> by_cases hq : q = a <;>
    simp [Matrix.mul_apply,spin,hp,hq]

omit [DecidableEq ι] in
private theorem sum_spin (Y R : Matrix ι κ ℝ) :
    ∑ p, ∑ q, pairing (spin Y p q) (spin R p q) =
      2 * ((Fintype.card κ : ℝ)-1) * pairing Y R := by
  let C (p : κ) := ∑ i, Y i p * R i p
  have h (p q : κ) : pairing (spin Y p q) (spin R p q) =
      C p + C q - (if p = q then 2 * C p else 0) := by
    change ∑ i, rowInner (spin Y p q) (spin R p q) i = _
    simp only [spin_inner]
    by_cases hpq : p = q
    · subst q
      simp [spin]
      ring
    · simp only [C,spin,of_apply,hpq,Ne.symm hpq,ite_false,ite_true]
      simp [neg_mul,sum_add_distrib]
  have hc : ∑ p, C p = pairing Y R := sum_comm
  simp only [h, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true, ← mul_sum, hc]
  ring

omit [DecidableEq κ] in
private theorem residual_tangent (hY : Feasible Y) (Q : Matrix ι ι ℝ) :
    Tangent Y (slack Q Y * Y) := by
  intro i
  have h := gradient_tangent hY Q i
  simp only [gradient, Matrix.smul_apply, smul_eq_mul, mul_left_comm (Y i _) (-2),
    ← mul_sum] at h
  linarith

private theorem spin_normal (hQ : Q.IsHermitian) (hY : Feasible Y)
    (hc : ConcaveAt Q Y 0) (p q : κ) :
    tangentProject Y (spin (slack Q Y * Y) p q) = 0 := by
  let f (a b : κ) := pairing (spin Y a b) (spin (slack Q Y * Y) a b)
  have hn (a b : κ) : 0 ≤ f a b := by
    simpa only [mul_spin] using tangent_form_nonneg hc (spin_tangent Y a b)
  have hz : ∑ a, ∑ b, f a b = 0 := by
    unfold f
    rw [sum_spin]
    have h : pairing Y (slack Q Y * Y) = 0 := sum_eq_zero fun i _ => residual_tangent hY Q i
    rw [h,mul_zero]
  have hp := single_le_sum (f := fun a => ∑ b, f a b)
    (fun a _ => sum_nonneg fun b _ => hn a b) (mem_univ p)
  have hq := single_le_sum (f := f p) (fun b _ => hn p b) (mem_univ q)
  rw [← mul_spin]
  apply zero_curvature_kernel hQ hY hc (spin_tangent Y p q)
  rw [mul_spin]
  exact le_antisymm ((hq.trans hp).trans_eq hz) (hn p q)

/-- Proposition 3.3 in the stronger symmetric-cost form. -/
theorem automatic_stationarity (hQ : Q.IsHermitian) (hY : Feasible Y)
    (hk : 3 ≤ Fintype.card κ) (hc : ConcaveAt Q Y 0) : Stationary Q Y := by
  let R := slack Q Y * Y
  ext i p
  have hsum : ∑ q, tangentProject Y (spin R p q) i q = 0 := by
    simp only [R,spin_normal hQ hY hc,Matrix.zero_apply,sum_const_zero]
  have hnorm : ∑ q, Y i q * Y i q = 1 := hY i
  have hr : ∑ q, Y i q * R i q = 0 := residual_tangent hY Q i
  have hterm (q : κ) : tangentProject Y (spin R p q) i q =
      R i p - (if p = q then R i p else 0) -
      (R i p * (Y i q * Y i q) - Y i p * (Y i q * R i q)) := by
    rw [tangentProject_apply, spin_inner]
    by_cases hpq : p = q
    · subst q
      simp [spin]
      ring
    · simp [spin,hpq]
      ring
  simp only [hterm, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    sum_ite_eq, mem_univ, ite_true, ← mul_sum, hnorm, hr] at hsum
  have hk3 : (3 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hk
  change R i p = 0
  apply (mul_eq_zero.mp (show ((Fintype.card κ : ℝ) - 2) * R i p = 0 by linarith)).resolve_left
  linarith

theorem cost_rank_curvature_only (hQ : Q.PosSemidef) (hY : Feasible Y)
    (hk : 3 ≤ Fintype.card κ) (hr : Q.rank ≤ Fintype.card κ)
    (hc : ConcaveAt Q Y 0) : objective Q Y = sdp Q :=
  cost_rank_threshold hQ hY (by omega) hr ⟨automatic_stationarity hQ.isHermitian hY hk hc,hc⟩

/-- The width restriction cannot be removed. The tangent Hessian vanishes
at the two coordinate vectors, even though their gradient is nonzero. -/
theorem width_two_nonstationary :
    let Q := (allOnes : Matrix (Fin 2) (Fin 2) ℝ)
    let Y := (1 : Matrix (Fin 2) (Fin 2) ℝ)
    Q.PosSemidef ∧ Feasible Y ∧ (∀ V, Tangent Y V → hessianForm Q Y V = 0) ∧
      ConcaveAt Q Y 0 ∧ ¬Stationary Q Y ∧ gradient Q Y ≠ 0 ∧
      objective Q Y = 2 ∧ sdp Q = 4 := by
  intro Q Y
  have hV (V : Matrix (Fin 2) (Fin 2) ℝ) (ht : Tangent Y V) : hessianForm Q Y V = 0 := by
    have hdiag (i : Fin 2) : V i i = 0 := by
      simpa [Y,Matrix.one_apply,ite_mul] using ht i
    norm_num [hessianForm,slack,multiplier,Q,Y,pairing,Fin.sum_univ_two,gram_apply,
      Matrix.diagonal_apply,hdiag]
  have hn : ¬ Stationary Q Y := by
    intro hs
    have hh := congrFun (congrFun hs 0) 1
    norm_num [Q,Y,slack] at hh
  refine ⟨(binary_mem_elliptope (x := fun _ => 1) (fun _ => Or.inr rfl)).1,
    by simp [Feasible,Y,gram], hV, fun V ht => by rw [hV V ht,zero_mul], hn, ?_, ?_, ?_⟩
  · intro h
    rw [gradient] at h
    exact hn ((smul_eq_zero.mp h).resolve_left (by norm_num))
  · norm_num [objective,pairing,Q,Y,gram,Fin.sum_univ_two]
  · let W : Matrix (Fin 2) Unit ℝ := of fun _ _ => 1
    let x : Fin 2 → ℝ := ![1,-1]
    have hs : slack Q W = vecMulVec x x := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [slack,multiplier,Q,W,x,gram_apply,Fin.sum_univ_two,
          Matrix.diagonal_apply,vecMulVec_apply]
    have hw : Feasible W := by simp [Feasible,W]
    have hp : (slack Q W).PosSemidef := by
      rw [hs]
      simpa using Matrix.posSemidef_vecMulVec_self_star x
    rw [← slack_certificate hw hp]
    norm_num [objective,pairing,Q,W,gram_apply,Fin.sum_univ_two]

end
end SharpPSD
