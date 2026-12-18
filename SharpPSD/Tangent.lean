module

public import SharpPSD.Model

/-! The orthogonal row projection and the matrix action that realizes the Hessian form. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def rowInner (Y V : Matrix ι κ ℝ) (i : ι) : ℝ := ∑ a, Y i a * V i a

def tangentProject (Y V : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  of fun i a => V i a - rowInner Y V i * Y i a

omit [Fintype ι] in
@[simp] theorem tangentProject_apply (Y V : Matrix ι κ ℝ) (i : ι) (a : κ) :
    tangentProject Y V i a = V i a - rowInner Y V i * Y i a := rfl

omit [Fintype ι] in
theorem tangentProject_tangent {Y : Matrix ι κ ℝ} (hY : Feasible Y) (V : Matrix ι κ ℝ) :
    Tangent Y (tangentProject Y V) := by
  intro i
  have h : ∑ a, Y i a * Y i a = 1 := hY i
  simp only [tangentProject_apply, mul_sub, sum_sub_distrib]
  simp_rw [mul_left_comm (Y i _) (rowInner Y V i), ← mul_sum, h, mul_one]
  exact sub_self _

omit [Fintype ι] in
theorem tangentProject_eq_of_tangent {Y V : Matrix ι κ ℝ} (hV : Tangent Y V) :
    tangentProject Y V = V := by
  ext i a
  have h : rowInner Y V i = 0 := hV i
  simp [h]

omit [Fintype ι] in
theorem tangentProject_sub (Y V W : Matrix ι κ ℝ) :
    tangentProject Y (V-W) = tangentProject Y V - tangentProject Y W := by
  ext i a
  simp only [tangentProject_apply, Matrix.sub_apply, rowInner, mul_sub, sum_sub_distrib, sub_mul]
  ring

omit [Fintype ι] in
theorem tangentProject_add (Y V W : Matrix ι κ ℝ) :
    tangentProject Y (V+W) = tangentProject Y V + tangentProject Y W := by
  ext i a
  simp only [tangentProject_apply, Matrix.add_apply, rowInner, mul_add, sum_add_distrib, add_mul]
  ring

omit [Fintype ι] in
theorem tangentProject_smul (Y V : Matrix ι κ ℝ) (c : ℝ) :
    tangentProject Y (c • V) = c • tangentProject Y V := by
  ext i a
  simp only [tangentProject_apply, Matrix.smul_apply, smul_eq_mul, rowInner, mul_sub]
  simp_rw [mul_left_comm (Y i _) c, ← mul_sum]
  ring

omit [Fintype ι] in
theorem tangent_sub {Y V W : Matrix ι κ ℝ} (hV : Tangent Y V) (hW : Tangent Y W) :
    Tangent Y (V-W) := by
  intro i
  simp only [Matrix.sub_apply, mul_sub, sum_sub_distrib, hV i, hW i, sub_self]

theorem pairing_comm {μ : Type*} [Fintype μ] (V W : Matrix ι μ ℝ) :
    pairing V W = pairing W V := by
  simp only [pairing, mul_comm]

theorem pairing_add_left {μ : Type*} [Fintype μ] (V W Z : Matrix ι μ ℝ) :
    pairing (V + W) Z = pairing V Z + pairing W Z := by
  simp [pairing, add_mul, sum_add_distrib]

theorem pairing_add_right {μ : Type*} [Fintype μ] (V W Z : Matrix ι μ ℝ) :
    pairing V (W + Z) = pairing V W + pairing V Z := by
  simp [pairing, mul_add, sum_add_distrib]

theorem pairing_smul_right {μ : Type*} [Fintype μ] (c : ℝ) (V W : Matrix ι μ ℝ) :
    pairing V (c • W) = c * pairing V W := by
  simp only [pairing, Matrix.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum]

theorem pairing_zero_right {μ : Type*} [Fintype μ] (V : Matrix ι μ ℝ) :
    pairing V 0 = 0 := by simp [pairing]

theorem pairing_nonneg_self (V : Matrix ι κ ℝ) : 0 ≤ pairing V V :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

theorem pairing_self_eq_zero (V : Matrix ι κ ℝ) : pairing V V = 0 ↔ V = 0 := by
  constructor
  · intro h
    ext i a
    have hi := single_le_sum (f := fun i => ∑ j, V i j * V i j)
      (fun i _ => sum_nonneg fun j _ => mul_self_nonneg (V i j)) (mem_univ i)
    have ha := single_le_sum (f := fun j => V i j * V i j) (fun j _ => mul_self_nonneg (V i j))
      (mem_univ a)
    change ∑ j, V i j * V i j ≤ pairing V V at hi
    have hle := ha.trans (h ▸ hi)
    change V i a = 0
    nlinarith [sq_nonneg (V i a)]
  · rintro rfl
    exact pairing_zero_right _

theorem pairing_tangentProject {Y V : Matrix ι κ ℝ} (hV : Tangent Y V) (W : Matrix ι κ ℝ) :
    pairing V (tangentProject Y W) = pairing V W := by
  simp only [pairing]
  apply sum_congr rfl
  intro i _
  have hi : ∑ a, V i a * Y i a = 0 := by simpa only [mul_comm] using hV i
  simp only [tangentProject_apply, mul_sub, sum_sub_distrib]
  simp_rw [mul_left_comm (V i _) (rowInner Y W i), ← mul_sum, hi, mul_zero, sub_zero]

theorem pairing_mul_right (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) :
    pairing V (A * V) = pairing A (gram V) := by
  simp only [pairing, Matrix.mul_apply, gram_apply, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  ring

theorem pairing_mul_swap {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (V W : Matrix ι κ ℝ) :
    pairing V (A * W) = pairing W (A * V) := by
  simp only [pairing, Matrix.mul_apply, mul_sum]
  simp_rw [sum_comm (f := fun a j => _ * (_ * W j a))]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro j _
  have h : A j i = A i j := by simpa using hA.apply i j
  rw [h]
  ring

variable [DecidableEq ι]

def hessianAction (Q : Matrix ι ι ℝ) (Y V : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  (-2 : ℝ) • tangentProject Y (slack Q Y * V)

theorem hessianAction_form {Y V : Matrix ι κ ℝ} (hV : Tangent Y V) (Q : Matrix ι ι ℝ) :
    pairing V (hessianAction Q Y V) = hessianForm Q Y V := by
  rw [hessianAction, pairing_smul_right, pairing_tangentProject hV, pairing_mul_right, hessianForm]

theorem hessianAction_add (Q : Matrix ι ι ℝ) (Y V W : Matrix ι κ ℝ) :
    hessianAction Q Y (V+W) = hessianAction Q Y V + hessianAction Q Y W := by
  simp only [hessianAction, Matrix.mul_add, tangentProject_add, smul_add]

end
end SharpPSD
