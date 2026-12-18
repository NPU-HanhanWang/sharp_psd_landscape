module

public import SharpPSD.WeightedSpanEq

/-! Appendix A. Kernel of the map A ↦ Φ(A). Row-wise normality makes
every product (yᵢyᵢᵀ)A symmetric, so spanning implies the same for BA
whenever B is symmetric. This does not require the moment conditions. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD

noncomputable section

variable {ι κ : Type*} [Fintype κ] {Y : Matrix ι κ ℝ} {A : Matrix κ κ ℝ}

private theorem product_symmetric_of_phi_zero
    (hs : QuadraticSpan Y) (hz : symmetricMode Y A = 0)
    (B : Matrix κ κ ℝ) (hB : Bᵀ = B) : (B * A)ᵀ = B * A := by
  have hBA : B ∈ projectorSpan Y := by
    rw [quadraticSpan_iff_projectorSpan.mp hs, mem_symmetricMatrices]
    exact hB
  clear hB
  induction hBA using Submodule.span_induction with
  | mem C h =>
    obtain ⟨i, rfl⟩ := h
    have hr (a : κ) : (Y * A) i a = rowInner Y (Y * A) i * Y i a := by
      have ha := congrFun (congrFun hz i) a
      rw [symmetricMode, tangentProject_apply, Matrix.zero_apply] at ha
      exact sub_eq_zero.mp ha
    have he (a b : κ) : (vecMulVec (Y i) (Y i) * A) a b =
        Y i a * (rowInner Y (Y*A) i * Y i b) := by
      rw [← hr b]
      simp only [Matrix.mul_apply, vecMulVec_apply, mul_assoc, mul_sum]
    ext a b
    rw [transpose_apply, he, he]
    ring
  | zero => simp
  | add B C _ _ hB hC => rw [Matrix.add_mul,transpose_add,hB,hC]
  | smul c B _ hB => rw [Matrix.smul_mul,transpose_smul,hB]

/-- Under (span), the kernel of Φ is exactly the scalar matrices. -/
theorem phi_kernel [DecidableEq κ] [Nonempty κ] (hf : Feasible Y) (hs : QuadraticSpan Y)
    (A : Matrix κ κ ℝ) :
    symmetricMode Y A = 0 ↔ ∃ c : ℝ, A = c • (1 : Matrix κ κ ℝ) := by
  constructor
  · intro hz
    have hd (i j : κ) (hij : i ≠ j) : A i j = 0 := by
      let D := diagonal (Pi.single i (1 : ℝ))
      have hm := product_symmetric_of_phi_zero hs hz D (diagonal_transpose _)
      have h := congrFun (congrFun hm j) i
      simpa [D, diagonal_mul, Pi.single_eq_of_ne hij.symm] using h
    let a := Classical.choice (inferInstance : Nonempty κ)
    have ha (i j : κ) : ((allOnes : Matrix κ κ ℝ) * A) i j = A j j := by
      rw [Matrix.mul_apply, sum_eq_single j]
      · simp
      · intro b _ hbj
        rw [hd b j hbj,mul_zero]
      · simp
    have hm := product_symmetric_of_phi_zero hs hz allOnes (by ext; simp)
    refine ⟨A a a, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst j
      have h := congrFun (congrFun hm i) a
      rw [transpose_apply,ha,ha] at h
      simpa using h
    · simp [hd i j hij,hij]
  · rintro ⟨c,rfl⟩
    rw [symmetricMode,Matrix.mul_smul,Matrix.mul_one,tangentProject_smul]
    have hp : tangentProject Y Y = 0 := by
      ext i a
      have hi : rowInner Y Y i = 1 := hf i
      rw [tangentProject_apply,hi,one_mul,sub_self,Matrix.zero_apply]
    rw [hp,smul_zero]

end
end SharpPSD
