module

public import SharpPSD.FourthOperator
public import SharpPSD.RankIncidence
public import SharpPSD.WeightedSimplex

/-! Characteristic polynomial of the fourth moment operator for simplex
edges, in coordinates on all matrices. The zero block is the skew part. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix Polynomial

namespace SharpPSD

noncomputable section

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

local instance : LinearOrder (Option κ) := inferInstanceAs (LinearOrder (WithBot κ))

def orientEdge (e : UEdge (Option κ)) : SimplexEdge κ := ⟨e.val,ne_of_lt e.property⟩

def edgeOuter (κ : Type*) [Fintype κ] [LinearOrder κ] :
    Matrix (κ × κ) (UEdge (Option κ)) ℝ :=
  of fun ab e => simplexFrame κ (orientEdge e) ab.1 * simplexFrame κ (orientEdge e) ab.2

omit [Fintype κ] in
private theorem edge_delta (e f : UEdge (Option κ)) :
    ((delta e.val.1 f.val.1 + delta e.val.2 f.val.2 -
       delta e.val.1 f.val.2 - delta e.val.2 f.val.1) / 2)^2 =
      1/2 * (if e = f then 1 else 0) + 1/4 *
        (delta e.val.1 f.val.1 + delta e.val.1 f.val.2 +
          (delta e.val.2 f.val.1 + delta e.val.2 f.val.2)) := by
  rcases e with ⟨⟨i,j⟩,h⟩
  rcases f with ⟨⟨p,q⟩,g⟩
  dsimp only at h g
  simp only [delta,Subtype.mk.injEq,Prod.mk.injEq]
  have hn : i ≠ j := ne_of_lt h
  have hn' : p ≠ q := ne_of_lt g
  have ho : i = q → j ≠ p := by
    rintro rfl rfl
    exact (lt_asymm h g)
  split_ifs <;> norm_num <;> grind

/-- The Gram matrix of the outer products on unordered edges. -/
theorem edgeOuter_gram (κ : Type*) [Fintype κ] [LinearOrder κ] :
    (edgeOuter κ)ᵀ * edgeOuter κ =
      (1/2 : ℝ) • 1 + (1/4 : ℝ) •
      ((edgeIncidence (Option κ))ᵀ * edgeIncidence (Option κ)) := by
  ext e f
  have h : ((edgeOuter κ)ᵀ * edgeOuter κ) e f =
      gram (simplexFrame κ) (orientEdge e) (orientEdge f) ^ 2 := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type,gram_apply,pow_two,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [transpose_apply,edgeOuter,of_apply]
    ring
  rw [h, simplexFrame_gram, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, incidence_edge]
  exact edge_delta e f

/-- Eigenvalues of the unordered edge Gram matrix normalized by 2/m,
with a free global multiplier. -/
theorem edgeOuter_charpoly (r : ℝ) (hk : 2 ≤ Fintype.card κ) :
    let m := Fintype.card κ + 1
    ((r * 2 / (m : ℝ)) • ((edgeOuter κ)ᵀ * edgeOuter κ)).charpoly =
      (X - C (r / m)) ^ (m * (m - 3) / 2) *
      (X - C (r / 2)) ^ (m - 1) * (X - C r) := by
  intro m
  have hm : 3 ≤ Fintype.card (Option κ) := by rw [Fintype.card_option]; omega
  have hm' : Fintype.card (Option κ) = m := Fintype.card_option
  have hp : (0 : ℝ) < m := by unfold m; positivity
  rw [edgeOuter_gram,smul_add,smul_smul,smul_smul,incidence_affine_charpoly _ _ hm,hm']
  rw [show r * 2 / (m : ℝ) * (1/2) = r / m by ring,
    show r / m + r * 2 / (m : ℝ) * (1/4) * (m - 2) = r/2 by field_simp; ring,
    show r / m + r * 2 / (m : ℝ) * (1/4) * (2*m - 2) = r by field_simp; ring]

private theorem edge_double (f : Option κ → Option κ → ℝ)
    (hs : ∀ i j, f i j = f j i) (hz : ∀ i, f i i = 0) :
    (∑ e : SimplexEdge κ, f e.val.1 e.val.2) =
      2 * ∑ e : UEdge (Option κ), f e.val.1 e.val.2 := by
  have he := Fintype.sum_subtype_add_sum_subtype
    (fun e : Option κ × Option κ => e.1 = e.2) (fun e => f e.1 e.2)
  have h0 : ∑ e : {e : Option κ × Option κ // e.1 = e.2}, f e.val.1 e.val.2 = 0 := by
    apply sum_eq_zero
    intro e _
    rw [e.property,hz]
  rw [h0,zero_add,Fintype.sum_prod_type] at he
  rw [unordered_sum f hs]
  simpa only [hz,sum_const_zero,sub_zero] using he

theorem simplex_fourth_identity (hk : 2 ≤ Fintype.card κ) :
    fourthOperator (simplexFrame κ) =
      (2 / ((Fintype.card κ : ℝ)+1)) • (edgeOuter κ * (edgeOuter κ)ᵀ) := by
  ext ab cd
  let v := fun i j a => (simplexVertex κ i a - simplexVertex κ j a) / Real.sqrt 2
  let f := fun i j => v i j ab.1 * v i j ab.2 * (v i j cd.1 * v i j cd.2)
  have h : ∀ i j, f i j = f j i := by intros; unfold f v; ring
  have h0 : ∀ i, f i i = 0 := by simp [f,v]
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  change (Fintype.card κ : ℝ) / Fintype.card (SimplexEdge κ) *
      (∑ e : SimplexEdge κ, f e.val.1 e.val.2) = _ *
      (∑ e : UEdge (Option κ), f e.val.1 e.val.2)
  rw [edge_double f h h0,simplexEdge_card,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hk0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (by omega : 0 < Fintype.card κ)
  field_simp

/-- Full polynomial of the transfer matrix, with zero multiplicity k(k-1)/2
from the skew matrices and all three multiplicities in the simplex paragraph. -/
theorem simplex_fourth_charpoly (r : ℝ) (hk : 2 ≤ Fintype.card κ) :
    let k := Fintype.card κ
    ((r • fourthOperator (simplexFrame κ))).charpoly =
      X ^ (k * (k - 1) / 2) *
      ((X - C (r / ((k : ℝ)+1))) ^ ((k+1) * (k-2) / 2) *
        (X - C (r / 2)) ^ k * (X - C r)) := by
  intro k
  have h0 := unordered_card (Option κ)
  rw [Fintype.card_option,Nat.add_sub_cancel] at h0
  have hk1 : k * (k - 1) = k * k - k := by rw [Nat.mul_sub,mul_one]
  have h1 : 2 * Fintype.card (UEdge (Option κ)) = k*k+k := by
    simpa [k,add_mul] using h0
  have hle : Fintype.card (UEdge (Option κ)) ≤ Fintype.card (κ × κ) := by
    rw [Fintype.card_prod]
    change _ ≤ k*k
    have : k ≤ k*k := Nat.le_mul_of_pos_left _ (by unfold k; omega)
    omega
  have hd : Fintype.card (κ × κ) - Fintype.card (UEdge (Option κ)) = k * (k - 1) / 2 := by
    rw [Fintype.card_prod]
    change k*k - _ = _
    omega
  have he := edgeOuter_charpoly r hk
  dsimp only at he
  rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,
    show Fintype.card κ + 1 - 3 = Fintype.card κ - 2 by omega] at he
  rw [simplex_fourth_identity hk,smul_smul, ← Matrix.smul_mul,
    Matrix.charpoly_mul_comm_of_le _ _ hle,Matrix.mul_smul,hd, ← mul_div_assoc,he]

end
end SharpPSD
