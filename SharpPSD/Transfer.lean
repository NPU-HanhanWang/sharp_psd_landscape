module

public import SharpPSD.Saddle
public import SharpPSD.FourthOperator

@[expose] public section
open scoped BigOperators Matrix Topology
open Finset Matrix Filter Polynomial

namespace SharpPSD
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]


/-- Flattened coefficients in the standard matrix-unit basis. -/
def coeffs (A : Matrix κ κ ℝ) (j : κ × κ) := A j.1 j.2

def asSquare (v : κ × κ → ℝ) : Matrix κ κ ℝ := of fun i j => v (i,j)

def transfer (Y : Matrix ι κ ℝ) (A : Matrix κ κ ℝ) :=
  asSquare (fourthOperator Y *ᵥ coeffs A)

omit [DecidableEq ι] [DecidableEq κ] in
theorem transfer_eq (Y : Matrix ι κ ℝ) (A : Matrix κ κ ℝ) :
    transfer Y A = ((Fintype.card κ : ℝ)/Fintype.card ι) •
      (Yᵀ * (of fun i b => rowInner Y (Y*A) i * Y i b)) := by
  ext a b
  simp only [transfer, asSquare, of_apply, fourthOperator, mulVec, dotProduct, coeffs,
    Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply,
    rowInner, mul_sum, sum_mul]
  conv_lhs =>
    rw [sum_comm]
    arg 2
    ext d
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
  ring

variable [Nonempty ι] [Nonempty κ] {Y : Matrix ι κ ℝ}

omit [DecidableEq ι] in
theorem transfer_cross (h : CenteredTight Y) (A : Matrix κ κ ℝ) :
    Yᵀ * symmetricMode Y A =
      ((Fintype.card ι : ℝ)/Fintype.card κ) • (A - transfer Y A) := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hk : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  rw [show symmetricMode Y A =
    Y*A - of (fun i b => rowInner Y (Y*A) i * Y i b) from rfl, Matrix.mul_sub,
    transpose_mul_rotation h, transfer_eq, smul_sub, smul_smul,
    show ((Fintype.card ι : ℝ)/Fintype.card κ) * (Fintype.card κ / (Fintype.card ι : ℝ)) = 1
      by field_simp, one_smul]

omit [DecidableEq ι] in
theorem transfer_norm (h : CenteredTight Y) (A : Matrix κ κ ℝ) :
    pairing (symmetricMode Y A) (symmetricMode Y A) =
      (Fintype.card ι : ℝ)/Fintype.card κ * pairing A (A-transfer Y A) := by
  have ht : Tangent Y (symmetricMode Y A) := tangentProject_tangent h.feasible _
  rw [show pairing (symmetricMode Y A) (symmetricMode Y A) = pairing (symmetricMode Y A) (Y*A)
    from pairing_tangentProject ht _, pairing_cross, transfer_cross h, pairing_comm, pairing_smul_right]

/-- A linear endomorphism on the actual tangent subspace. -/
def tangentHessian (Q : Matrix ι ι ℝ) (hY : Feasible Y) :
    Module.End ℝ (tangentSpace Y) where
  toFun V := ⟨hessianAction Q Y V.val, (tangentSpace Y).smul_mem (-2:ℝ)
      ((mem_tangentSpace _ _).mpr (tangentProject_tangent hY _))⟩
  map_add' V W := Subtype.ext (hessianAction_add Q Y V.val W.val)
  map_smul' c V := Subtype.ext (by
    change hessianAction Q Y (c • V.val) = c • hessianAction Q Y V.val
    rw [hessianAction, hessianAction, Matrix.mul_smul, tangentProject_smul, smul_comm])

abbrev CoefSpace (κ : Type*) := (κ → ℝ) × (κ × κ → ℝ)

def synthesis (h : Feasible Y) : CoefSpace κ →ₗ[ℝ] tangentSpace Y where
  toFun p := ⟨constantMode Y p.1 + symmetricMode Y (asSquare p.2),
    (tangentSpace Y).add_mem
      ((mem_tangentSpace _ _).mpr (tangentProject_tangent h _))
      ((mem_tangentSpace _ _).mpr (tangentProject_tangent h _))⟩
  map_add' p q := Subtype.ext (by
    change constantMode Y (p.1+q.1) + symmetricMode Y (asSquare p.2 + asSquare q.2) =
      constantMode Y p.1 + symmetricMode Y (asSquare p.2) +
      (constantMode Y q.1 + symmetricMode Y (asSquare q.2))
    rw [symmetricMode, Matrix.mul_add, tangentProject_add,
      show constantMode Y (p.1+q.1) = constantMode Y p.1 + constantMode Y q.1 from
        tangentProject_add Y (rowConstant p.1) (rowConstant q.1)]
    unfold symmetricMode
    abel)
  map_smul' c p := Subtype.ext (by
    change constantMode Y (c • p.1) + symmetricMode Y (c • asSquare p.2) =
      c • (constantMode Y p.1 + symmetricMode Y (asSquare p.2))
    rw [smul_add, show constantMode Y (c • p.1) = c • constantMode Y p.1 from
      tangentProject_smul Y (rowConstant p.1) c]
    unfold symmetricMode
    rw [Matrix.mul_smul, tangentProject_smul])

def momentsMap (Y : Matrix ι κ ℝ) (a : ℝ) : tangentSpace Y →ₗ[ℝ] CoefSpace κ where
  toFun V := (fun j => 2 * a / Fintype.card ι * ∑ i, V.val i j,
    coeffs ((2 * Fintype.card κ / (Fintype.card ι : ℝ)) • (Yᵀ * V.val)))
  map_add' V W := by
    change (_,coeffs (_ • (Yᵀ * (V.val+W.val)))) = _ + _
    rw [Matrix.mul_add, smul_add]
    apply Prod.ext
    · funext j; simp [sum_add_distrib, mul_add]
    · rfl
  map_smul' c V := by
    change (_,coeffs (_ • (Yᵀ * (c • V.val)))) = _ • _
    rw [Matrix.mul_smul, smul_comm]
    apply Prod.ext
    · funext j; simp [← mul_sum]; ring
    · rfl


theorem operator_factor (h : CenteredTight Y) (a : ℝ) :
    tangentHessian (frameCost a Y) h.feasible =
      (synthesis h.feasible).comp (momentsMap Y a) - (2:ℝ) • 1 := by
  apply LinearMap.ext
  intro V
  apply Subtype.ext
  change hessianAction (frameCost a Y) Y V.val =
    constantMode Y (fun j => 2 * a / Fintype.card ι * ∑ i, V.val i j) +
      symmetricMode Y ((2 * Fintype.card κ / (Fintype.card ι : ℝ)) • (Yᵀ * V.val)) -
      (2:ℝ) • V.val
  have hm : rowConstant (ι := ι) (fun j => 2 * a / Fintype.card ι * ∑ i, V.val i j) =
      (2*a) • (meanProjector * V.val) := by
    rw [meanProjector_mul]
    ext i j
    simp only [rowConstant, of_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hv := tangentProject_eq_of_tangent ((mem_tangentSpace _ _).mp V.property)
  rw [constantMode, hm, symmetricMode, Matrix.mul_smul, ← Matrix.mul_assoc Y,
    hessianAction, slack, frameCost_multiplier h, diagonal_one, Matrix.sub_mul, Matrix.one_mul,
    tangentProject_sub, hv, frameCost, Matrix.add_mul, Matrix.smul_mul, frameProjector, gram,
    Matrix.smul_mul, tangentProject_add, tangentProject_smul, tangentProject_smul,
    tangentProject_smul, tangentProject_smul]
  module

def constantEigen (κ : Type*) [Fintype κ] (a : ℝ) :=
  2 * (a * ((Fintype.card κ : ℝ)-1)/Fintype.card κ - 1)

omit [DecidableEq ι] in
theorem reverse_factor (h : CenteredTight Y) (h3 : ThirdMoment Y) (a : ℝ) :
    (momentsMap Y a).comp (synthesis h.feasible) - (2:ℝ) • 1 =
      LinearMap.prodMap (constantEigen κ a • (1 : Module.End ℝ (κ → ℝ)))
        (((-2:ℝ) • fourthOperator Y).mulVecLin) := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hk : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  apply LinearMap.ext
  rintro ⟨b,v⟩
  let A := asSquare v
  apply Prod.ext
  · funext j
    change 2*a/Fintype.card ι * (∑ i, (constantMode Y b + symmetricMode Y A) i j) -
      2*b j = constantEigen κ a * b j
    simp only [Matrix.add_apply, sum_add_distrib, columnSum_constantMode h,
      columnSum_symmetricMode h.centered h3, constantEigen]
    field_simp; ring
  · funext p
    change ((2 * Fintype.card κ / (Fintype.card ι : ℝ)) •
      (Yᵀ * (constantMode Y b + symmetricMode Y A))) p.1 p.2 - 2*v p =
        (((-2:ℝ) • fourthOperator Y) *ᵥ v) p
    rw [Matrix.mul_add, transpose_mul_constantMode h.centered h3, zero_add, transfer_cross h,
      smul_smul, show 2 * (Fintype.card κ : ℝ) / Fintype.card ι *
        ((Fintype.card ι : ℝ) / Fintype.card κ) = 2 by field_simp, smul_mulVec]
    change 2 * (v p - (fourthOperator Y *ᵥ v) p) - 2 * v p =
      -2 * (fourthOperator Y *ᵥ v) p
    ring

theorem transfer_action (h : CenteredTight Y) (h3 : ThirdMoment Y) (a : ℝ)
    (A : Matrix κ κ ℝ) :
    hessianAction (frameCost a Y) Y (symmetricMode Y A) =
      (-2:ℝ) • symmetricMode Y (transfer Y A) := by
  let L := synthesis h.feasible
  let M := momentsMap Y a
  let p : CoefSpace κ := (0, coeffs A)
  have e : tangentHessian (frameCost a Y) h.feasible (L p) =
      L ((M.comp L - (2:ℝ) • 1) p) := by
    rw [operator_factor h]
    simp only [L,M,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,
      one_apply_eq_self,map_sub,map_smul]
  have ez : constantMode Y 0 = 0 := by ext; simp [constantMode, rowConstant, rowInner]
  unfold M L at e
  rw [reverse_factor h h3] at e
  have eq := congrArg Subtype.val e
  change hessianAction (frameCost a Y) Y (constantMode Y 0 + symmetricMode Y A) =
    constantMode Y (constantEigen κ a • (0 : κ → ℝ)) +
      symmetricMode Y (asSquare (((-2:ℝ) • fourthOperator Y) *ᵥ coeffs A)) at eq
  rw [smul_zero, ez, zero_add, zero_add, smul_mulVec] at eq
  rw [eq]
  change symmetricMode Y ((-2:ℝ) • transfer Y A) = _
  rw [symmetricMode, Matrix.mul_smul, tangentProject_smul]
  rfl

section
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

theorem switched_charpoly (L : E →ₗ[ℝ] F) (M : F →ₗ[ℝ] E) (c : ℝ) :
    (X+C c) ^ Module.finrank ℝ E * (L.comp M - c • (1 : Module.End ℝ F)).charpoly =
    (X+C c) ^ Module.finrank ℝ F * (M.comp L - c • (1 : Module.End ℝ E)).charpoly := by
  let e := Module.finBasis ℝ E
  let f := Module.finBasis ℝ F
  have h := Matrix.charpoly_mul_comm' (LinearMap.toMatrix e f L) (LinearMap.toMatrix f e M)
  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, LinearMap.charpoly_toMatrix,
    LinearMap.charpoly_toMatrix, Fintype.card_fin, Fintype.card_fin] at h
  have g := congrArg (fun p : ℝ[X] => p.comp (X+C c)) h
  simpa only [LinearMap.charpoly_sub_smul, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.X_comp] using g

theorem scalar_charpoly (c : ℝ) :
    (c • (1 : Module.End ℝ E)).charpoly = (X-C c)^Module.finrank ℝ E := by
  simpa only [neg_smul, sub_neg_eq_add, zero_add, LinearMap.charpoly_zero, Polynomial.pow_comp,
    Polynomial.X_comp, map_neg, ← sub_eq_add_neg] using
    LinearMap.charpoly_sub_smul (0 : Module.End ℝ E) (-c)
end

/-- Shifted Sylvester identity. A factor X+2 in the transfer polynomial
accounts for scalar matrices in the kernel of Φ. -/
theorem hessian_polynomial_identity (h : CenteredTight Y) (h3 : ThirdMoment Y) (a : ℝ) :
    let k := Fintype.card κ
    (X+C 2)^(k+k*k) * (tangentHessian (frameCost a Y) h.feasible).charpoly =
      (X+C 2)^(Fintype.card ι * (k-1)) *
        ((X-C (constantEigen κ a))^k * ((-2:ℝ) • fourthOperator Y).charpoly) := by
  have e := switched_charpoly (synthesis h.feasible) (momentsMap Y a) 2
  rw [← operator_factor h, reverse_factor h h3, LinearMap.charpoly_prodMap, scalar_charpoly,
    Matrix.charpoly_mulVecLin, tangentSpace_finrank h.feasible,
    Module.finrank_fintype_fun_eq_card] at e
  simpa only [CoefSpace, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod] using e

end
end SharpPSD
