module

public import SharpPSD.WeightedStrict
public import SharpPSD.Dimensions

/-! Necessity of quadratic spanning, and the lower bound on the size of antipodal frames. -/

@[expose] public section

open scoped BigOperators Matrix Topology
open Finset Matrix Filter

namespace SharpPSD
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {d : ι → ℝ} {Y : Matrix ι κ ℝ}

private theorem sqrt_path {H : Matrix κ κ ℝ} (hH : Hᵀ = H) :
    ∃ B : ℝ → Matrix κ κ ℝ, Continuous B ∧ B 0 = 1 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), B t * (B t)ᵀ = 1 + t • H := by
  have h : H.IsHermitian := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hH
  let U := Unitary.conjStarAlgAut ℝ (Matrix κ κ ℝ) h.eigenvectorUnitary
  let D := fun t : ℝ => diagonal (fun i => Real.sqrt (1 + t * h.eigenvalues i))
  have hd : Continuous D := by
    apply continuous_matrix
    intro i j
    simp only [D, diagonal_apply]
    by_cases hij : i = j
    · simp only [hij, ite_true]
      fun_prop
    · simp [hij, continuous_const]
  have hs : H = U (diagonal h.eigenvalues) := by
    simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using h.spectral_theorem
  refine ⟨fun t => U (D t), ?_, ?_, ?_⟩
  · simp only [U, Unitary.conjStarAlgAut_apply]
    fun_prop
  · simp [D]
  · have hp : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < 1 + t * h.eigenvalues i := by
      apply eventually_all.mpr
      intro i
      exact (show Continuous (fun t => 1 + t * h.eigenvalues i) by fun_prop).continuousAt.eventually
        (lt_mem_nhds (by norm_num : 0 < 1 + 0 * h.eigenvalues i))
    filter_upwards [hp] with t ht
    have hu (M : Matrix κ κ ℝ) : (U M)ᵀ = U Mᵀ := by
      simpa only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        (map_star U M).symm
    have he : D t * (D t)ᵀ = 1 + t • diagonal h.eigenvalues := by
      rw [show (D t)ᵀ = D t from diagonal_transpose _]
      dsimp [D]
      rw [diagonal_mul_diagonal, ← diagonal_smul,
        ← diagonal_one, diagonal_add]
      exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (ht i).le)
    rw [hu, ← map_mul, he, map_add, map_one, map_smul, ← hs]

omit [DecidableEq ι] [Fintype ι] [DecidableEq κ] in
private theorem quadratic_vanish {A : Matrix κ κ ℝ} (h : Tangent Y (Y*A)) (i : ι) :
    (Y * (A + Aᵀ) * Yᵀ) i i = 0 := by
  have e : (Y*A*Yᵀ) i i = 0 := by
    rw [Matrix.mul_apply]
    simpa only [transpose_apply, mul_comm] using h i
  have he : (Y*A*Yᵀ)ᵀ = Y*Aᵀ*Yᵀ := by simp [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, ← he, transpose_apply, e, add_zero]


variable [Nonempty ι] [Nonempty κ]

/-- A nonzero symmetric perturbation annihilating every row quadratic form produces an
equal-value point off the orthogonal orbit in every neighborhood. -/
theorem weighted_strict_requires_span (h : WeightedMoments d Y) (a : ℝ)
    (hs : StrictLocalMaxModulo (weightedCost d a Y) Y) : QuadraticSpan Y := by
  intro A ht
  let H := A + Aᵀ
  have hsym : Hᵀ = H := by simp [H, add_comm]
  obtain ⟨B,hB,hB0,hpos⟩ := sqrt_path hsym
  obtain ⟨_,U,hU,hYU,hloc⟩ := hs
  have hv : ∀ᶠ t in 𝓝 (0:ℝ), Y * B t ∈ U :=
    (show Continuous (fun t => Y * B t) by fun_prop).continuousAt.eventually
      (hU.mem_nhds (by simpa [hB0] using hYU))
  have hchoose : ∀ᶠ t in 𝓝[>] (0:ℝ), Y * B t ∈ U ∧ B t * (B t)ᵀ = 1 + t • H ∧ 0 < t := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hv, mem_nhdsWithin_of_mem_nhds hpos,
      self_mem_nhdsWithin] with t ht₁ ht₂ ht₃
    exact ⟨ht₁,ht₂,ht₃⟩
  obtain ⟨t,hWt,hBt,ht0⟩ := hchoose.exists
  let W := Y * B t
  have hW : Feasible W := by
    intro i
    rw [gram, show W = Y * B t from rfl, transpose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc Y (B t), hBt, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      show (Y*Yᵀ) i i = 1 from h.feasible i, show (Y * H * Yᵀ) i i = 0 from quadratic_vanish ht i,
      mul_zero, add_zero]
  have hw : weightedCost d a Y * W = diagonal d * W := by
    rw [show W = Y * B t from rfl, ← Matrix.mul_assoc, weightedCost_factor h, Matrix.mul_assoc]
  have hval : objective (weightedCost d a Y) W = objective (weightedCost d a Y) Y := by
    rw [weightedCost_value h, objective, ← pairing_mul_right, hw, pairing_mul_right, pairing_diagonal]
    exact sum_congr rfl (fun i _ => by rw [hW i, mul_one])
  obtain ⟨O,hO,he⟩ := (hloc W hWt hW hval.ge).1
  have hB_eq : B t = O := by
    have he' := congrArg ((Yᵀ * diagonal d) * ·) he
    change Yᵀ * diagonal d * (Y * B t) = _ at he'
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.tight, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.one_mul] at he'
    have hk : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    exact smul_right_injective _ (div_pos h.mass hk).ne' he'
  have hOt : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  rw [hB_eq, hOt, eq_comm, add_eq_left] at hBt
  have hh : A + Aᵀ = 0 := (smul_eq_zero.mp hBt).resolve_left ht0.ne'
  exact eq_neg_of_add_eq_zero_right hh

theorem frame_strict_requires_span (h : CenteredTight Y) (h3 : ThirdMoment Y) (a : ℝ)
    (hs : StrictLocalMaxModulo (frameCost a Y) Y) : QuadraticSpan Y :=
  weighted_strict_requires_span (WeightedMoments.of_unit h h3) a (by simpa only [weightedCost_one])


omit [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] in
private theorem span_card_bound (hs : QuadraticSpan Y) (P : ι → Prop) [DecidablePred P]
    (hc : ∀ i, P i ∨ ∃ j, P j ∧ Y j = -Y i) :
    Fintype.card κ * (Fintype.card κ + 1) / 2 ≤ Fintype.card {i // P i} := by
  let E : symmetricMatrices κ →ₗ[ℝ] ({i // P i} → ℝ) :=
    { toFun := fun S i => rowInner Y (Y * S.val) i.val
      map_add' := by
        intro S T
        funext i
        simp [rowInner, Matrix.mul_add, mul_add, sum_add_distrib]
      map_smul' := by
        intro c S
        funext i
        simp [rowInner, Matrix.mul_smul, mul_left_comm _ c, ← mul_sum] }
  have hinj : Function.Injective E := by
    apply (injective_iff_map_eq_zero _).mpr
    intro S he
    have hz (i : ι) (hi : P i) : rowInner Y (Y * S.val) i = 0 := congrFun he ⟨i,hi⟩
    have ht : Tangent Y (Y * S.val) := by
      intro i
      rcases hc i with hi | ⟨j,hj,hji⟩
      · exact hz i hi
      · have heq : rowInner Y (Y * S.val) j = rowInner Y (Y * S.val) i := by
          simp only [rowInner, Matrix.mul_apply, hji, Pi.neg_apply, neg_mul, sum_neg_distrib,
            mul_neg, neg_neg]
        exact heq.symm.trans (hz j hj)
    have ha := hs S.val ht
    rw [(mem_symmetricMatrices _).mp S.property] at ha
    apply Subtype.ext
    ext i j
    have heq := congrFun (congrFun ha i) j
    change S.val i j = -S.val i j at heq
    change S.val i j = 0
    linarith
  have hl := LinearMap.finrank_le_finrank_of_injective hinj
  let := LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
  rw [symmetricMatrices_finrank, Module.finrank_fintype_fun_eq_card] at hl
  exact hl

private theorem choose_orientation (α : Type*) :
    ∃ R : α → α → Prop, ∀ a b, a ≠ b → (R a b ↔ ¬R b a) := by
  let : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  exact ⟨(· < ·), fun _ _ h => ⟨fun he => not_lt.mpr he.le,
    fun he => lt_of_le_of_ne (le_of_not_gt he) h⟩⟩

omit [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] in
/-- Each side of a choice of signs already determines every quadratic form.
Repeated rows are allowed and no matching of multiplicities is assumed. -/
theorem antipodal_minimal (hf : Feasible Y) (hs : QuadraticSpan Y)
    (hop : ∀ i, ∃ j, Y j = - Y i) :
    Fintype.card κ * (Fintype.card κ + 1) ≤ Fintype.card ι := by
  classical
  obtain ⟨R,hR⟩ := choose_orientation (κ → ℝ)
  let P : ι → Prop := fun i => R (Y i) (-Y i)
  have hne (i : ι) : Y i ≠ -Y i := by
    intro he
    have hz (a : κ) : Y i a = 0 := by
      have ha := congrFun he a
      change Y i a = -Y i a at ha
      linarith
    have hn := hf i
    simp [hz] at hn
  have hp := span_card_bound hs P (by
    intro i
    by_cases hi : P i
    · exact Or.inl hi
    obtain ⟨j,hj⟩ := hop i
    refine Or.inr ⟨j, ?_, hj⟩
    unfold P at *
    rw [hj, neg_neg]
    exact (hR _ _ (Ne.symm (hne i))).mpr hi)
  have hn := span_card_bound hs (fun i => ¬ P i) (by
    intro i
    by_cases hi : P i
    · obtain ⟨j,hj⟩ := hop i
      refine Or.inr ⟨j, ?_, hj⟩
      unfold P at *
      rw [hj, neg_neg]
      exact (hR _ _ (hne i)).mp hi
    exact Or.inl hi)
  rw [Fintype.card_subtype_compl P] at hn
  have hd : 2 ∣ Fintype.card κ * (Fintype.card κ + 1) := by
    rcases Nat.even_or_odd (Fintype.card κ) with he | ho
    · exact dvd_mul_of_dvd_left he.two_dvd _
    · exact dvd_mul_of_dvd_right ho.add_one.two_dvd _
  have hc := Fintype.card_subtype_le P
  omega

end
end SharpPSD
