module

public import SharpPSD.Spectrum
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Orthogonal alignment and the exact stationarity identity for a feasible chord. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def rightOrthogonal : Set (Matrix κ κ ℝ) := {O | Oᵀ * O = 1}

def Orbit (Y W : Matrix ι κ ℝ) : Prop := ∃ O ∈ rightOrthogonal, W = Y*O

def RotationNormal (Y V : Matrix ι κ ℝ) : Prop :=
  ∀ R : Matrix κ κ ℝ, Rᵀ = -R → pairing V (Y*R) = 0

theorem orthogonal_isCompact : IsCompact (rightOrthogonal (κ := κ)) := by
  have hc : IsClosed (rightOrthogonal (κ := κ)) :=
    isClosed_eq (by fun_prop : Continuous (fun O : Matrix κ κ ℝ => Oᵀ*O)) continuous_const
  let box : Set (Matrix κ κ ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset hc ?_
  intro O hO i _ j _
  have hcol : ∑ a, O a j * O a j = 1 := by
    have h : Oᵀ*O = 1 := hO
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply, ite_true] using
      congrFun (congrFun h j) j
  have hentry : O i j * O i j ≤ 1 := hcol ▸ single_le_sum
    (f := fun a => O a j * O a j) (fun a _ => mul_self_nonneg _) (mem_univ i)
  exact ⟨by nlinarith, by nlinarith⟩

omit [Fintype ι] [DecidableEq ι] in
theorem gram_mul_orthogonal (Y : Matrix ι κ ℝ) {O : Matrix κ κ ℝ} (hO : O ∈ rightOrthogonal) :
    gram (Y*O) = gram Y := by
  have h : Oᵀ*O = 1 := hO
  have h' : O*Oᵀ = 1 := mul_eq_one_comm.mp h
  rw [gram, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc O, h', Matrix.one_mul, gram]

omit [Fintype ι] [DecidableEq ι] in
theorem feasible_mul_orthogonal {Y : Matrix ι κ ℝ} (hY : Feasible Y)
    {O : Matrix κ κ ℝ} (hO : O ∈ rightOrthogonal) : Feasible (Y*O) := by
  intro i
  rw [gram_mul_orthogonal Y hO]
  exact hY i

omit [DecidableEq ι] [DecidableEq κ] in
private theorem pairing_right_mul_transpose (Y W : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) :
    pairing Y (W*R) = pairing W (Y*Rᵀ) := by
  simp only [pairing, Matrix.mul_apply, transpose_apply, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  ring

private theorem orthogonal_exp {R : Matrix κ κ ℝ} (hR : Rᵀ = -R) (t : ℝ) :
    NormedSpace.exp (t • R) ∈ rightOrthogonal := by
  change (NormedSpace.exp (t • R))ᵀ * NormedSpace.exp (t • R) = 1
  rw [← Matrix.exp_transpose, transpose_smul, hR, smul_neg,
    ← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl (t • R))),
    neg_add_cancel, NormedSpace.exp_zero]

private theorem exp_entry_derivative (R : Matrix κ κ ℝ) (a b : κ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • R) a b) (R a b) 0 := by
  open scoped Matrix.Norms.Frobenius in
  have h := hasDerivAt_exp_smul_const' R (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, mul_one] at h
  let L := (Matrix.entryLinearMap ℝ ℝ a b).mkContinuous 1 (by
    intro X
    change ‖X a b‖ ≤ 1 * ‖X‖
    rw [one_mul]
    exact Matrix.norm_apply_le_frobenius_norm X a b)
  exact L.hasFDerivAt.comp_hasDerivAt 0 h

omit [DecidableEq ι] in
theorem orthogonal_alignment (Y W : Matrix ι κ ℝ) :
    ∃ O ∈ rightOrthogonal, pairing Y W ≤ pairing Y (W*O) ∧ RotationNormal Y (W*O-Y) := by
  let f (O : Matrix κ κ ℝ) := pairing Y (W*O)
  have hf : Continuous f := by
    unfold f pairing
    fun_prop
  have hn : (rightOrthogonal (κ := κ)).Nonempty := ⟨1, by simp [rightOrthogonal]⟩
  obtain ⟨O, hO, hmax⟩ := orthogonal_isCompact.exists_isMaxOn hn hf.continuousOn
  refine ⟨O, hO, ?_, ?_⟩
  · have h := hmax (show (1 : Matrix κ κ ℝ) ∈ rightOrthogonal by simp [rightOrthogonal])
    simpa [f] using h
  · intro R hR
    let Z := W*O
    let F (t : ℝ) := pairing Y (Z * NormedSpace.exp (t • R))
    have hloc : IsLocalMax F 0 := by
      apply Filter.Eventually.of_forall
      intro t
      have hx : Oᵀ*O = 1 := hO
      have hh : O * NormedSpace.exp (t • R) ∈ rightOrthogonal := by
        change (O * _)ᵀ * (O * _) = 1
        rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hx, Matrix.one_mul]
        exact orthogonal_exp hR t
      have h := hmax hh
      simpa [F, f, Z, Matrix.mul_assoc] using h
    have hd : HasDerivAt F (pairing Y (Z*R)) 0 := by
      simp only [F, pairing, Matrix.mul_apply]
      apply HasDerivAt.fun_sum
      intro i _
      apply HasDerivAt.fun_sum
      intro j _
      apply HasDerivAt.const_mul
      exact HasDerivAt.fun_sum fun a _ => (exp_entry_derivative R a j).const_mul (Z i a)
    have hz := hloc.deriv_eq_zero
    rw [hd.deriv, pairing_right_mul_transpose, hR, Matrix.mul_neg] at hz
    have hZ : pairing Z (Y*R) = 0 := by
      rwa [← neg_one_smul ℝ, pairing_smul_right, neg_one_mul, neg_eq_zero] at hz
    have hY : pairing Y (Y*R) = 0 := by
      have ht := rotationMode_tangent Y hR
      simp only [pairing]
      exact sum_eq_zero (fun i _ => ht i)
    show pairing (Z-Y) (Y*R) = 0
    rw [pairing_sub_left, hZ, hY, sub_self]

end
end SharpPSD
