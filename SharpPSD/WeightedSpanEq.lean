module

public import SharpPSD.WeightedSpan
public import SharpPSD.WeightedSimplex

/-! The exact submodule version of (span) and the fourth-moment test in Appendix A. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD
noncomputable section

variable {ι κ : Type*} [Fintype κ] {Y : Matrix ι κ ℝ}

def projectorSpan (Y : Matrix ι κ ℝ) : Submodule ℝ (Matrix κ κ ℝ) :=
  Submodule.span ℝ (Set.range fun i => vecMulVec (Y i) (Y i))

omit [Fintype κ] in
theorem projectorSpan_le (Y : Matrix ι κ ℝ) : projectorSpan Y ≤ symmetricMatrices κ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [SetLike.mem_coe, mem_symmetricMatrices]
  ext a b
  simp [vecMulVec_apply, mul_comm]

private theorem projector_value (Y : Matrix ι κ ℝ) (A : Matrix κ κ ℝ) (i : ι) :
    pairing A (vecMulVec (Y i) (Y i)) = rowInner Y (Y*A) i := by
  simp only [rowInner, Matrix.mul_apply, pairing, vecMulVec_apply, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  ring

private theorem projector_transpose (Y : Matrix ι κ ℝ) (A : Matrix κ κ ℝ) (i : ι) :
    rowInner Y (Y*Aᵀ) i = rowInner Y (Y*A) i := by
  rw [← projector_value, ← projector_value]
  simp only [pairing, vecMulVec_apply, transpose_apply]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

theorem quadraticSpan_iff_symmetric_test :
    QuadraticSpan Y ↔ ∀ A : Matrix κ κ ℝ, Aᵀ = A → Tangent Y (Y*A) → A = 0 := by
  constructor
  · intro hs A he ht
    have h := hs A ht
    rw [he] at h
    ext i j
    have hij := congrFun (congrFun h i) j
    change A i j = -A i j at hij
    change A i j = 0
    linarith
  · intro hs A ht
    have h : Tangent Y (Y*(A + Aᵀ)) := by
      intro i
      have he : rowInner Y (Y*A) i = 0 := ht i
      have he' : rowInner Y (Y*Aᵀ) i = 0 := (projector_transpose Y A i).trans he
      simp only [Matrix.mul_add, Matrix.add_apply, mul_add, sum_add_distrib]
      exact (congrArg₂ (· + ·) he he').trans (zero_add _)
    exact eq_neg_of_add_eq_zero_right (hs _ (by simp [add_comm]) h)

private def projectorPairing (Y : Matrix ι κ ℝ) :
    symmetricMatrices κ →ₗ[ℝ] (projectorSpan Y →ₗ[ℝ] ℝ) where
  toFun A :=
    { toFun := fun B => pairing A.val B.val
      map_add' := fun B C => pairing_add_right _ _ _
      map_smul' := fun c B => pairing_smul_right c _ _ }
  map_add' A B := by
    apply LinearMap.ext
    intro C
    exact pairing_add_left _ _ _
  map_smul' c A := by
    apply LinearMap.ext
    intro C
    change pairing (c • A.val) C.val = c * pairing A.val C.val
    rw [pairing_comm, pairing_smul_right, pairing_comm]

/-- The dual criterion used by the strictness proof is exactly (span). -/
theorem quadraticSpan_iff_projectorSpan :
    QuadraticSpan Y ↔ projectorSpan Y = symmetricMatrices κ := by
  rw [quadraticSpan_iff_symmetric_test]
  constructor
  · intro hs
    have hinj : Function.Injective (projectorPairing Y) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro A he
      apply Subtype.ext
      apply hs A.val ((mem_symmetricMatrices _).mp A.property)
      intro i
      let B : projectorSpan Y := ⟨vecMulVec (Y i) (Y i), Submodule.subset_span ⟨i,rfl⟩⟩
      have hv : pairing A.val (vecMulVec (Y i) (Y i)) = 0 := LinearMap.congr_fun he B
      exact (projector_value Y A.val i).symm.trans hv
    apply Submodule.eq_of_le_of_finrank_le (projectorSpan_le Y)
    have hi := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_linearMap, Module.finrank_self, mul_one] at hi
  · intro hs A he ht
    have hm : A ∈ projectorSpan Y := hs.symm ▸ (mem_symmetricMatrices _).mpr he
    have hz (B : Matrix κ κ ℝ) (hB : B ∈ projectorSpan Y) : pairing A B = 0 := by
      induction hB using Submodule.span_induction with
      | mem B h =>
        obtain ⟨i,rfl⟩ := h
        exact (projector_value Y A i).trans (ht i)
      | zero => exact pairing_zero_right _
      | add B C _ _ hB hC => rw [pairing_add_right, hB, hC, add_zero]
      | smul c B _ hB => rw [pairing_smul_right, hB, mul_zero]
    exact (pairing_self_eq_zero A).mp (hz A hm)


variable [Fintype ι] [DecidableEq κ]

/-- Contraction of the fourth moment tensor with a symmetric matrix. -/
theorem fourth_quadratic_contraction (h : FourthMoment Y) (A : Matrix κ κ ℝ)
    (hA : Aᵀ = A) (a b : κ) :
    ∑ i, (Y i a * Y i b) * rowInner Y (Y*A) i =
      ((Fintype.card ι : ℝ) / ((Fintype.card κ : ℝ) * (Fintype.card κ + 2))) *
        (delta a b * A.trace + 2 * A a b) := by
  let c := (Fintype.card ι : ℝ) / ((Fintype.card κ : ℝ) * (Fintype.card κ + 2))
  calc
    _ = ∑ p, ∑ q, (∑ i, Y i a * Y i b * Y i p * Y i q) * A p q := by
      simp only [← projector_value, pairing, vecMulVec_apply, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
      simp only [sum_mul]
      exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
    _ = c * ∑ p, ∑ q, (delta a b * delta p q + delta a p * delta b q +
          delta a q * delta b p) * A p q := by
      simp only [h a b]
      simp only [c, mul_sum, mul_assoc]
    _ = _ := by
      congr 1
      simp only [add_mul, sum_add_distrib, mul_assoc, delta, ite_mul, zero_mul, mul_ite,
        mul_zero, sum_ite_eq, mem_univ, ite_true, trace]
      have hb (p : κ) : ∑ q, (if b = p then if a = q then A p q else 0 else 0) =
          if b = p then A p a else 0 := by
        by_cases he : b = p <;> simp [he]
      have hsum : ∑ p, ∑ q, (if b = p then if a = q then A p q else 0 else 0) =
          ∑ p, (if b = p then A p a else 0) := sum_congr rfl (fun p _ => hb p)
      have hab : A b a = A a b := congrFun (congrFun hA a) b
      simp only [one_mul]
      rw [hsum]
      simp only [sum_ite_eq, mem_univ, ite_true, Matrix.diag, hab]
      split_ifs
      · ring
      · simp only [sum_const_zero, zero_add]
        ring


/-- The unnormalized version of the expectation formula in Appendix A. -/
theorem fourth_quadratic_sum (h : FourthMoment Y) (A : Matrix κ κ ℝ)
    (hA : Aᵀ = A) :
    ∑ i, (rowInner Y (Y*A) i)^2 =
      ((Fintype.card ι : ℝ) / ((Fintype.card κ : ℝ) * (Fintype.card κ + 2))) *
        (2 * pairing A A + A.trace ^ 2) := by
  let c := (Fintype.card ι : ℝ) / ((Fintype.card κ : ℝ) * (Fintype.card κ + 2))
  calc
    _ = ∑ a, ∑ b, A a b * ∑ i, (Y i a * Y i b) * rowInner Y (Y*A) i := by
      simp only [pow_two, ← projector_value, pairing, vecMulVec_apply, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ =>
        sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))))
    _ = ∑ a, ∑ b, c * (2 * (A a b * A a b) + A a b * delta a b * A.trace) := by
      simp only [fourth_quadratic_contraction h A hA, c]
      exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
    _ = _ := by
      have he : ∑ a, ∑ b, A a b * delta a b = A.trace := by
        simp [delta, mul_ite, trace, Matrix.diag]
      simp only [← mul_sum, sum_add_distrib, ← sum_mul, he, c, pairing, pow_two]

variable [Nonempty ι] [Nonempty κ]

theorem fourth_quadratic_positive (h : FourthMoment Y) (A : Matrix κ κ ℝ)
    (hA : Aᵀ = A) (hne : A ≠ 0) : 0 < ∑ i, (rowInner Y (Y*A) i)^2 := by
  rw [fourth_quadratic_sum h A hA]
  have hp : 0 < pairing A A := lt_of_le_of_ne (pairing_nonneg_self A)
    (Ne.symm (mt (pairing_self_eq_zero A).mp hne))
  positivity

theorem quadraticSpan_of_fourth (h : FourthMoment Y) : QuadraticSpan Y := by
  apply quadraticSpan_iff_symmetric_test.mpr
  intro A hA ht
  by_contra he
  have hh (i : ι) : rowInner Y (Y*A) i = 0 := ht i
  have hp := fourth_quadratic_positive h A hA he
  simp [hh] at hp

theorem fourth_projectorSpan (h : FourthMoment Y) : projectorSpan Y = symmetricMatrices κ :=
  quadraticSpan_iff_projectorSpan.mp (quadraticSpan_of_fourth h)

omit [Fintype ι] [Nonempty ι] [Nonempty κ] in
theorem simplex_projectorSpan :
    projectorSpan (simplexFrame κ) = symmetricMatrices κ :=
  quadraticSpan_iff_projectorSpan.mp (simplexFrame_span κ)

omit [Nonempty ι] [Nonempty κ] [DecidableEq κ] in
theorem antipodal_span_bound (hf : Feasible Y) (hs : projectorSpan Y = symmetricMatrices κ)
    (hop : ∀ i, ∃ j, Y j = -Y i) :
    Fintype.card κ * (Fintype.card κ + 1) ≤ Fintype.card ι :=
  antipodal_minimal hf (quadraticSpan_iff_projectorSpan.mpr hs) hop

end
end SharpPSD
