module

public import SharpPSD.FullSpectrum
public import SharpPSD.PhiKernel

@[expose] public section
open scoped BigOperators Matrix Topology
open Finset Matrix Filter

namespace SharpPSD
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]


variable {Y V : Matrix ι κ ℝ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem complement_iff (ht : Tangent Y V) :
    ((∀ b, pairing V (constantMode Y b) = 0) ∧
      ∀ A, pairing V (symmetricMode Y A) = 0) ↔
    (∀ j, ∑ i, V i j = 0) ∧ Yᵀ * V = 0 := by
  classical
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro j
      have he := h₁ (Pi.single j 1)
      rw [constantMode, pairing_tangentProject ht] at he
      simpa [pairing, rowConstant, Pi.single_apply, mul_ite] using he
    · apply (pairing_self_eq_zero _).mp
      rw [← pairing_cross, ← pairing_tangentProject ht]
      exact h₂ _
  · rintro ⟨h₁,h₂⟩
    refine ⟨constant_mode_orthogonal ht h₁, ?_⟩
    intro A
    rw [symmetricMode, pairing_tangentProject ht, pairing_cross, h₂,
      pairing_comm, pairing_zero_right]

omit [DecidableEq ι] in
theorem phi_orthogonal_constant (h : CenteredTight Y) (h3 : ThirdMoment Y)
    (A : Matrix κ κ ℝ) (b : κ → ℝ) :
    pairing (symmetricMode Y A) (constantMode Y b) = 0 :=
  constant_mode_orthogonal (tangentProject_tangent h.feasible _)
    (columnSum_symmetricMode h.centered h3 A) b

variable [Nonempty ι] [Nonempty κ]

omit [DecidableEq ι] in
theorem transfer_identity (h : CenteredTight Y) :
    transfer Y 1 = 1 := by
  have hz : symmetricMode Y 1 = 0 := by
    ext i j
    have he : rowInner Y Y i = 1 := h.feasible i
    simp [symmetricMode,he]
  have ht := transfer_cross h 1
  rw [hz, Matrix.mul_zero] at ht
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hk : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  exact (sub_eq_zero.mp ((smul_eq_zero.mp ht.symm).resolve_left (div_pos hn hk).ne')).symm

omit [DecidableEq ι] in
theorem transfer_fourth (h4 : FourthMoment Y) (A : Matrix κ κ ℝ) (hA : Aᵀ = A) :
    transfer Y A = ((Fintype.card κ : ℝ)+2)⁻¹ • ((2:ℝ) • A + A.trace • (1 : Matrix κ κ ℝ)) := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hk : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  rw [transfer_eq]
  ext a b
  have he : ∑ i, Y i a * (rowInner Y (Y*A) i * Y i b) =
      ∑ i, (Y i a * Y i b) * rowInner Y (Y*A) i := by
    apply sum_congr rfl
    intro i _; ring
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply, of_apply,
    he, fourth_quadratic_contraction h4 A hA, Matrix.add_apply, Matrix.one_apply, delta]
  field_simp
  ring

omit [DecidableEq κ] [Nonempty ι] [Nonempty κ] in
/-- A concavity test bounds every tangent eigenvalue, so a nonzero test
field at equality does realize a largest eigenvalue. -/
theorem hessian_eigenvalue_le {Q : Matrix ι ι ℝ} {τ r : ℝ}
    (hc : ConcaveAt Q Y τ) (ht : Tangent Y V) (hn : V ≠ 0)
    (he : hessianAction Q Y V = r • V) : r ≤ τ := by
  have h := hc _ ht
  rw [← hessianAction_form ht, he, pairing_smul_right] at h
  exact le_of_mul_le_mul_right h ((pairing_nonneg_self _).lt_of_ne
    (Ne.symm (mt (pairing_self_eq_zero _).mp hn)))

end
end SharpPSD
