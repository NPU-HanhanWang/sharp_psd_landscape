module

public import SharpPSD.Symmetric
public import SharpPSD.WeightedStrict
public import SharpPSD.Dimensions

@[expose] public section
open scoped BigOperators Matrix Topology
open Finset Matrix Filter

namespace SharpPSD
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]


/-- Linear and quadratic evaluations. -/
def evaluations (Y : Matrix ι κ ℝ) :
    ((κ → ℝ) × symmetricMatrices κ) →ₗ[ℝ] (ι → ℝ) :=
  Y.mulVecLin.coprod ((tangentConstraint Y).comp
    ({
      toFun := fun S => Y * S.val
      map_add' := fun A B => Matrix.mul_add Y A.val B.val
      map_smul' := fun c A => Matrix.mul_smul Y c A.val } : symmetricMatrices κ →ₗ[ℝ] Matrix ι κ ℝ))

variable {Y : Matrix ι κ ℝ} [Nonempty ι] [Nonempty κ]

omit [DecidableEq ι] in
theorem evaluation_injective (h : CenteredTight Y) (h3 : ThirdMoment Y)
    (hs : QuadraticSpan Y) : Function.Injective (evaluations Y) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨z,A⟩ he
  change Y *ᵥ z + rowInner Y (Y * A.val) = 0 at he
  have e : Yᵀ *ᵥ rowInner Y (Y * A.val) = 0 := by
    funext j
    have hh := columnSum_symmetricMode h.centered h3 A.val j
    simp only [symmetricMode, tangentProject_apply, sum_sub_distrib,
      columnSum_rotationMode h.centered, zero_sub, neg_eq_zero] at hh
    simpa only [mulVec, dotProduct, transpose_apply, Pi.zero_apply, mul_comm] using hh
  have hz := congrArg (fun v => Yᵀ *ᵥ v) he
  simp only [mulVec_add, e, add_zero, mulVec_mulVec, h.tight, smul_mulVec, one_mulVec,
    mulVec_zero] at hz
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hk : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hz' := (smul_eq_zero.mp hz).resolve_left (div_pos hn hk).ne'
  subst z
  rw [mulVec_zero, zero_add] at he
  have ha := hs A.val (fun i => congrFun he i)
  rw [(mem_symmetricMatrices _).mp A.property] at ha
  refine Prod.ext rfl (Subtype.ext ?_)
  ext i j
  have hh := congrFun (congrFun ha i) j
  change A.val i j = - A.val i j at hh
  change A.val i j = 0
  linarith

omit [DecidableEq ι] in
theorem span_dimension_bound (h : CenteredTight Y) (h3 : ThirdMoment Y)
    (hs : QuadraticSpan Y) :
    Fintype.card κ + Fintype.card κ * (Fintype.card κ+1)/2 ≤ Fintype.card ι := by
  have hi := LinearMap.finrank_le_finrank_of_injective (evaluation_injective h h3 hs)
  let := LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, symmetricMatrices_finrank,
    Module.finrank_fintype_fun_eq_card] at hi
  exact hi

omit [DecidableEq ι] in
theorem span_size (h : CenteredTight Y) (h3 : ThirdMoment Y)
    (hk : 2 ≤ Fintype.card κ) (hs : QuadraticSpan Y) :
    Fintype.card κ + 2 < Fintype.card ι := by
  have hn := span_dimension_bound h h3 hs
  have : 6 ≤ Fintype.card κ * (Fintype.card κ+1) := by nlinarith
  omega

/-- The critical factor has a null tangent field, strictly negative curvature
and higher feasible values in every neighborhood. -/
theorem critical_saddle (h : CenteredTight Y) (h3 : ThirdMoment Y)
    (hk : 2 ≤ Fintype.card κ) (hs : QuadraticSpan Y) :
    let k := (Fintype.card κ : ℝ)
    let Q := frameCost (k/(k-1)) Y
    SecondOrder Q Y ∧ objective Q Y = (k-1)/k * sdp Q ∧
      (∃ C, Tangent Y C ∧ C ≠ 0 ∧ hessianAction Q Y C = 0) ∧
      (∃ V, Tangent Y V ∧ hessianForm Q Y V < 0) ∧
      (∀ U ∈ 𝓝 Y, ∃ W ∈ U, Feasible W ∧ objective Q Y < objective Q W) := by
  intro k Q
  have H := frame_curvature_at h h3 hk (le_refl (0:ℝ))
  simp only [zero_div, add_zero, mul_one, zero_smul, mul_zero, sub_zero] at H
  obtain ⟨ha,hq,hr,hst,hc,he,hval⟩ := H
  have hk2 : 2 ≤ k := by dsimp [k]; exact_mod_cast hk
  have hn : k + 2 < Fintype.card ι := by dsimp [k]; exact_mod_cast span_size h h3 hk hs
  have ha2 : k/(k-1) ≤ 2 := (div_le_iff₀ (by linarith : 0 < k-1)).mpr (by linarith)
  refine ⟨⟨hst,hc⟩,hval,he,frame_negative_direction h hk _ (by change k+k/(k-1) < _; linarith),?_⟩
  intro U hU
  by_contra! hbad
  have hne : Q ≠ 0 := by
    intro he'
    change Q.rank = _ at hr
    rw [he', Matrix.rank_zero] at hr
    omega
  have hm : IsLocalMaxOn (objective Q) {W : Matrix ι κ ℝ | Feasible W} Y := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with W hw hf
    exact hbad W hw hf
  exact (strict_local_bound hq hne h.feasible hk hm).ne hval.symm

theorem range_sharp (h : CenteredTight Y) (h3 : ThirdMoment Y)
    (hk : 2 ≤ Fintype.card κ) (hs : QuadraticSpan Y) {τ : ℝ} (ht : 0 ≤ τ) :
    let k := (Fintype.card κ : ℝ)
    let Q := frameCost (k/(k-1)*(1+τ/2)) Y
    0 < sdp Q ∧ sdp (-Q) = 0 ∧ ConcaveAt Q Y τ ∧
      objective Q Y = sdp Q - (sdp Q + sdp (-Q))/k - Fintype.card ι * τ / 2 := by
  intro k Q
  obtain ⟨ha,hq,hr,_,hc,_,he⟩ := frame_curvature_at h h3 hk ht
  have hn := span_size h h3 hk hs
  have hz : sdp (-Q) = 0 := frame_lower_sdp h h3 (by omega) (one_pos.trans ha).le
  have hp : 0 < k := by dsimp [k]; exact_mod_cast (by omega : 0 < Fintype.card κ)
  refine ⟨nonzero_cost_sdp_pos hq ?_,hz,hc,?_⟩
  · intro h0
    change Q.rank = _ at hr
    rw [h0, Matrix.rank_zero] at hr
    omega
  · change objective Q Y = (k-1)/k*sdp Q - _ at he
    rw [hz,he]
    field_simp; ring

end
end SharpPSD
