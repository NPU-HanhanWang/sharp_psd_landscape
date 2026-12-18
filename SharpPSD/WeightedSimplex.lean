module

public import SharpPSD.WeightedStrict

/-! Section 4.2. Directed simplex edges in k coordinates.
Choose one vertex as origin. The other k vertices form the rows of
B = I + (1 + sqrt(k+1))⁻¹ J, so B Bᵀ = I + J. This is an isometric
coordinate realization of the differences eᵢ-eⱼ on the hyperplane. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD
noncomputable section

variable (κ : Type*) [Fintype κ] [DecidableEq κ]

abbrev SimplexEdge := {e : Option κ × Option κ // e.1 ≠ e.2}

theorem simplexEdge_card :
    Fintype.card (SimplexEdge κ) = Fintype.card κ * (Fintype.card κ + 1) := by
  let E : Option κ ≃ {e : Option κ × Option κ // e.1 = e.2} :=
    ⟨fun i => ⟨(i,i), rfl⟩, fun e => e.val.1, by intro i; rfl, by
      rintro ⟨⟨i,j⟩,h⟩
      change i = j at h
      subst j
      rfl⟩
  change Fintype.card {e : Option κ × Option κ // ¬e.1 = e.2} = _
  rw [Fintype.card_subtype_compl (fun e : Option κ × Option κ => e.1 = e.2),
    ← Fintype.card_congr E, Fintype.card_prod, Fintype.card_option, add_mul, one_mul,
    Nat.add_sub_cancel]

def simplexBase : Matrix κ κ ℝ :=
  of fun i a => delta i a + (1 + Real.sqrt ((Fintype.card κ : ℝ) + 1))⁻¹

def simplexVertex : Option κ → κ → ℝ
  | none => fun _ => 0
  | some i => simplexBase κ i

def simplexFrame : Matrix (SimplexEdge κ) κ ℝ := of fun e a =>
  (simplexVertex κ e.val.1 a - simplexVertex κ e.val.2 a) / Real.sqrt 2

variable {κ}

theorem simplexBase_symm (i a : κ) : simplexBase κ i a = simplexBase κ a i := by
  simp [simplexBase, delta, eq_comm]

theorem simplexBase_sum (a : κ) :
    ∑ i, simplexBase κ i a = Real.sqrt ((Fintype.card κ : ℝ) + 1) := by
  simp only [simplexBase, of_apply, sum_add_distrib, delta, sum_ite_eq', mem_univ, ite_true,
    sum_const, card_univ, nsmul_eq_mul]
  have hr := Real.sq_sqrt (show 0 ≤ (Fintype.card κ : ℝ) + 1 by positivity)
  field_simp
  nlinarith

theorem simplexBase_dot (i j : κ) :
    ∑ a, simplexBase κ i a * simplexBase κ j a = delta i j + 1 := by
  let u := (1 + Real.sqrt ((Fintype.card κ : ℝ) + 1))⁻¹
  have he : 2 * u + (Fintype.card κ : ℝ) * (u * u) = 1 := by
    have hr := Real.sq_sqrt (show 0 ≤ (Fintype.card κ : ℝ) + 1 by positivity)
    dsimp [u]
    field_simp
    nlinarith
  change ∑ a, (delta i a + u) * (delta j a + u) = delta i j + 1
  simp only [add_mul, mul_add, sum_add_distrib, delta, ite_mul, mul_ite, zero_mul, mul_zero,
    one_mul, mul_one, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
  linarith only [he]

theorem simplexBase_unit (κ : Type*) [Fintype κ] [DecidableEq κ] :
    IsUnit (simplexBase κ) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  let u := (1 + Real.sqrt ((Fintype.card κ : ℝ) + 1))⁻¹
  have he (i : κ) (v : κ → ℝ) : (simplexBase κ *ᵥ v) i = v i + u * ∑ j, v j := by
    simp [mulVec, dotProduct, simplexBase, delta, add_mul, sum_add_distrib, ite_mul,
      ← mul_sum, u]
  have hsum : ∑ i, (simplexBase κ *ᵥ x) i = ∑ i, (simplexBase κ *ᵥ y) i := by rw [hxy]
  simp only [he, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_assoc, ← one_add_mul] at hsum
  have hu : 0 < 1 + (Fintype.card κ : ℝ) * u := by dsimp [u]; positivity
  have hs : ∑ i, x i = ∑ i, y i := mul_left_cancel₀ hu.ne' hsum
  funext i
  have hi := congrFun hxy i
  rw [he, he, hs] at hi
  exact add_right_cancel hi

private theorem vertex_diff (i j : Option κ) (hne : i ≠ j) :
    ∑ a, (simplexVertex κ i a - simplexVertex κ j a) *
      (simplexVertex κ i a - simplexVertex κ j a) = 2 := by
  cases i <;> cases j
  · exact False.elim (hne rfl)
  · simp [simplexVertex, simplexBase_dot, delta]
    norm_num
  · simp [simplexVertex, simplexBase_dot, delta]
    norm_num
  · rename_i i j
    have hij : i ≠ j := by simpa using hne
    simp only [simplexVertex, sub_mul, mul_sub, sum_sub_distrib, simplexBase_dot]
    norm_num [delta, hij, Ne.symm hij]

theorem simplexFrame_feasible (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Feasible (simplexFrame κ) := by
  intro e
  simp only [gram_apply, simplexFrame, of_apply, div_mul_div_comm, ← sum_div,
    vertex_diff _ _ e.property, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

def reverseSimplexEdge (e : SimplexEdge κ) : SimplexEdge κ :=
  ⟨(e.val.2, e.val.1), Ne.symm e.property⟩

theorem simplexFrame_antipodal (e : SimplexEdge κ) (a : κ) :
    simplexFrame κ (reverseSimplexEdge e) a = - simplexFrame κ e a := by
  simp [simplexFrame, reverseSimplexEdge, ← neg_div]

private theorem edge_odd_sum (f : SimplexEdge κ → ℝ)
    (ho : ∀ e, f (reverseSimplexEdge e) = -f e) : ∑ e, f e = 0 := by
  let E : SimplexEdge κ ≃ SimplexEdge κ := ⟨reverseSimplexEdge, reverseSimplexEdge,
    (fun _ => rfl), (fun _ => rfl)⟩
  have he : ∑ e, f (reverseSimplexEdge e) = ∑ e, f e := E.sum_comp f
  simp only [ho, sum_neg_distrib] at he
  linarith

theorem simplexFrame_centered (a : κ) : ∑ e, simplexFrame κ e a = 0 :=
  edge_odd_sum _ (fun e => simplexFrame_antipodal e a)

theorem simplexFrame_third (κ : Type*) [Fintype κ] [DecidableEq κ] :
    ThirdMoment (simplexFrame κ) := by
  intro a b c
  apply edge_odd_sum
  intro e
  simp [simplexFrame_antipodal]


private theorem simplexVertex_dot (i j : Option κ) :
    ∑ a, simplexVertex κ i a * simplexVertex κ j a =
      delta i j - delta i none - delta none j + 1 := by
  cases i <;> cases j <;> simp [simplexVertex, simplexBase_dot, delta]

theorem simplexFrame_gram (e f : SimplexEdge κ) :
    gram (simplexFrame κ) e f =
      (delta e.val.1 f.val.1 + delta e.val.2 f.val.2 -
       delta e.val.1 f.val.2 - delta e.val.2 f.val.1) / 2 := by
  simp only [gram_apply, simplexFrame, of_apply, div_mul_div_comm, ← sum_div,
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2), sub_mul, mul_sub, sum_sub_distrib, simplexVertex_dot]
  ring

private theorem simplexVertex_column (a : κ) :
    ∑ i, simplexVertex κ i a = Real.sqrt ((Fintype.card κ : ℝ) + 1) := by
  simp [Fintype.sum_option, simplexVertex, simplexBase_sum]

private theorem simplexVertex_cross (a b : κ) :
    ∑ i, simplexVertex κ i a * simplexVertex κ i b = delta a b + 1 := by
  rw [Fintype.sum_option]
  simp only [simplexVertex, zero_mul, zero_add]
  simp_rw [simplexBase_symm _ a, simplexBase_symm _ b, simplexBase_dot]

private theorem distinctPair_sum (f : Option κ × Option κ → ℝ) (hz : ∀ i, f (i,i) = 0) :
    ∑ e : SimplexEdge κ, f e.val = ∑ i, ∑ j, f (i,j) := by
  have he := Fintype.sum_subtype_add_sum_subtype
    (fun e : Option κ × Option κ => e.1 = e.2) f
  have h0 : ∑ e : {e : Option κ × Option κ // e.1 = e.2}, f e.val = 0 := by
    apply sum_eq_zero
    rintro ⟨⟨i,j⟩,h⟩ _
    change i = j at h
    subst j
    exact hz i
  rw [h0, zero_add, Fintype.sum_prod_type] at he
  exact he

theorem simplexFrame_cross (a b : κ) :
    ∑ e, simplexFrame κ e a * simplexFrame κ e b =
      ((Fintype.card κ : ℝ) + 1) * delta a b := by
  let V := simplexVertex κ
  let f : Option κ × Option κ → ℝ := fun e =>
    (V e.1 a - V e.2 a) * (V e.1 b - V e.2 b)
  simp only [simplexFrame, of_apply, div_mul_div_comm, ← sum_div,
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  change (∑ e : SimplexEdge κ, f e.val) / 2 = _
  rw [distinctPair_sum f (by simp [f])]
  simp only [f,V,sub_mul,mul_sub,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum, ← sum_mul, simplexVertex_column, simplexVertex_cross, Fintype.card_option,
    Nat.cast_add, Nat.cast_one]
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ Fintype.card κ + 1 by positivity)
  nlinarith

theorem simplexFrame_tight (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty κ] :
    CenteredTight (simplexFrame κ) := by
  refine ⟨simplexFrame_feasible κ, simplexFrame_centered, ?_⟩
  ext a b
  have hk : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  simp only [Matrix.mul_apply, transpose_apply, simplexFrame_cross, Matrix.smul_apply,
    smul_eq_mul, simplexEdge_card, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Matrix.one_apply, delta]
  field_simp


private theorem edge_form (A : Matrix κ κ ℝ) (h : Tangent (simplexFrame κ) (simplexFrame κ * A))
    (i j : Option κ) (hne : i ≠ j) :
    ∑ a, (simplexVertex κ i a - simplexVertex κ j a) *
      ∑ p, (simplexVertex κ i p - simplexVertex κ j p) * A p a = 0 := by
  have he := h ⟨(i,j),hne⟩
  simp only [Matrix.mul_apply, simplexFrame, of_apply, div_mul_eq_mul_div, ← sum_div,
    ← mul_div_assoc] at he
  exact (div_eq_zero_iff.mp ((div_eq_zero_iff.mp he).resolve_right (by norm_num))).resolve_right
    (by norm_num)

theorem simplexFrame_span (κ : Type*) [Fintype κ] [DecidableEq κ] :
    QuadraticSpan (simplexFrame κ) := by
  intro A ht
  let B := simplexBase κ
  let M := B * A * Bᵀ
  have hM (i j : κ) : M i j = ∑ a, B j a * ∑ p, B i p * A p a := by
    simp only [M, Matrix.mul_apply, transpose_apply, mul_comm (B j _)]
  have hdiag (i : κ) : M i i = 0 := by
    rw [hM]
    simpa only [simplexVertex, sub_zero, B] using edge_form A ht (some i) none (by simp)
  have hskew : Mᵀ = -M := by
    ext i j
    rw [transpose_apply, Matrix.neg_apply]
    by_cases he : i = j
    · subst j
      simp [hdiag]
    · have h := edge_form A ht (some i) (some j) (by simpa using he)
      simp only [simplexVertex, sub_mul, sum_sub_distrib, mul_sub] at h
      have hm : M i i - M i j - (M j i - M j j) = 0 := by
        simp only [hM]
        exact h
      rw [hdiag, hdiag] at hm
      linarith
  have hu : IsUnit B := simplexBase_unit κ
  apply hu.mul_left_cancel
  apply ((Matrix.isUnit_transpose B).mpr hu).mul_right_cancel
  simp only [M, transpose_mul, transpose_transpose, ← Matrix.mul_assoc] at hskew
  simpa only [Matrix.mul_neg, Matrix.neg_mul] using hskew

theorem simplexFrame_data (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty κ] :
    Fintype.card (SimplexEdge κ) = Fintype.card κ * (Fintype.card κ + 1) ∧
    CenteredTight (simplexFrame κ) ∧ ThirdMoment (simplexFrame κ) ∧
    QuadraticSpan (simplexFrame κ) :=
  ⟨simplexEdge_card κ, simplexFrame_tight κ, simplexFrame_third κ, simplexFrame_span κ⟩


theorem simplexFrame_strict (κ : Type*) [Fintype κ] [DecidableEq κ] (hk : 2 ≤ Fintype.card κ)
    {a : ℝ} (ha : 1 < a) (hc : a < (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) :
    let Y := simplexFrame κ
    let Q := frameCost a Y
    Q.PosSemidef ∧ Q.rank = Fintype.card κ + 1 ∧ StrictLocalMaxModulo Q Y ∧
      objective Q Y / sdp Q = 1 / a ∧ objective Q Y / opt Q = 1 / a ∧
      ∃ W : Matrix (SimplexEdge κ) κ ℝ, Feasible W ∧
        objective Q W = sdp Q ∧ objective Q Y < objective Q W := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty (SimplexEdge κ) := Fintype.card_pos_iff.mp (by rw [simplexEdge_card]; positivity)
  have h := simplexFrame_tight κ
  obtain ⟨hm,_,hs,ho⟩ := frame_strict_of_span h (simplexFrame_third κ) hk
    (simplexFrame_span κ) ha hc
  exact ⟨frameCost_psd (one_pos.trans ha).le _, frameCost_rank h (one_pos.trans ha),
    hm, hs, ho, frame_nonglobal_factor h hk ha⟩

end
end SharpPSD
