module

public import SharpPSD.MomentFrame

/-! Appendix A. The vertex-edge incidence calculation and the characteristic
polynomial on unordered edges. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix Polynomial

namespace SharpPSD

noncomputable section

variable {ν : Type*} [Fintype ν] [LinearOrder ν]

abbrev UEdge (ν : Type*) [LinearOrder ν] := {e : ν × ν // e.1 < e.2}

/-- Double a symmetric sum over unordered edges to compute it over ordered
pairs, with the diagonal subtracted. -/
theorem unordered_sum (f : ν → ν → ℝ) (hs : ∀ i j, f i j = f j i) :
    2 * (∑ e : UEdge ν, f e.val.1 e.val.2) =
      (∑ i, ∑ j, f i j) - ∑ i, f i i := by
  have h : (∑ e : UEdge ν, f e.val.1 e.val.2) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [← sum_subtype (univ.filter (fun e : ν × ν => e.1 < e.2))
      (p := fun e : ν × ν => e.1 < e.2) (by simp) (fun e => f e.1 e.2),
      sum_filter,Fintype.sum_prod_type]
  have h' : (∑ e : UEdge ν, f e.val.1 e.val.2) =
      ∑ i, ∑ j, if j < i then f i j else 0 := by
    rw [h, sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs]
  rw [two_mul]
  conv_lhs =>
    lhs
    rw [h]
  conv_lhs =>
    rhs
    rw [h']
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  calc
    _ = ∑ j, (f i j - if i = j then f i j else 0) := by
      apply sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with hlt | he | hgt
      · simp [hlt,hlt.ne,not_lt_of_ge hlt.le]
      · simp [he]
      · simp [hgt,hgt.ne',not_lt_of_ge hgt.le]
    _ = _ := by simp [sum_sub_distrib]

theorem unordered_card (ν : Type*) [Fintype ν] [LinearOrder ν] :
    2 * Fintype.card (UEdge ν) = Fintype.card ν * (Fintype.card ν - 1) := by
  have h := unordered_sum (fun _ _ : ν => (1:ℝ)) (by intros; rfl)
  simp only [sum_const, card_univ,nsmul_eq_mul,mul_one] at h
  rcases isEmpty_or_nonempty ν with he|hn
  · simp
  have hpos : 1 ≤ Fintype.card ν := Fintype.card_pos
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hpos]
  push_cast
  linarith

def edgeIncidence (ν : Type*) [Fintype ν] [LinearOrder ν] :
    Matrix ν (UEdge ν) ℝ :=
  of fun i e => delta i e.val.1 + delta i e.val.2

omit [LinearOrder ν] in
private theorem indicator_product [DecidableEq ν] (i j : ν) :
    ∑ a, delta i a * delta j a = delta i j := by
  simp [delta]

omit [LinearOrder ν] in
private theorem indicator_sum [DecidableEq ν] (i : ν) :
    ∑ a, delta i a = 1 := by simp [delta]

theorem incidence_vertex (ν : Type*) [Fintype ν] [LinearOrder ν] :
    edgeIncidence ν * (edgeIncidence ν)ᵀ =
      ((Fintype.card ν : ℝ)-2) • (1 : Matrix ν ν ℝ) +
        vecMulVec (fun _ => 1) (fun _ => 1) := by
  ext i j
  let f : ν → ν → ℝ := fun a b => (delta i a + delta i b) * (delta j a + delta j b)
  have hs : ∀ a b, f a b = f b a := by intros; unfold f; ring
  have h := unordered_sum f hs
  have ht : ∑ a, ∑ b, f a b = 2 * (Fintype.card ν : ℝ) * delta i j + 2 := by
    simp only [f, add_mul, mul_add, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum, ← sum_mul, indicator_product, indicator_sum]
    ring
  have hd : ∑ a, f a a = 4 * delta i j := by
    simp only [f,add_mul,mul_add,sum_add_distrib,indicator_product]
    ring
  rw [ht,hd] at h
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, vecMulVec_apply]
  change (∑ e : UEdge ν, f e.val.1 e.val.2) = _ * delta i j + _
  linarith

theorem incidence_edge (e f : UEdge ν) :
    ((edgeIncidence ν)ᵀ * edgeIncidence ν) e f =
      delta e.val.1 f.val.1 + delta e.val.1 f.val.2 +
        (delta e.val.2 f.val.1 + delta e.val.2 f.val.2) := by
  have h (i j : ν) : ∑ a, delta a i * delta a j = delta i j := by
    simp [delta,eq_comm]
  simp only [Matrix.mul_apply, transpose_apply, edgeIncidence, of_apply,
    add_mul, mul_add, sum_add_distrib, h]
  ring

omit [LinearOrder ν] in
theorem charpoly_add_scalar [DecidableEq ν] (M : Matrix ν ν ℝ) (r : ℝ) :
    (r • (1 : Matrix ν ν ℝ) + M).charpoly = M.charpoly.comp (X - C r) := by
  have h := Matrix.charpoly_sub_scalar M (-r)
  rw [map_neg,map_neg,sub_neg_eq_add,← sub_eq_add_neg,add_comm] at h
  simpa only [Matrix.scalar_apply,Matrix.smul_one_eq_diagonal] using h

omit [LinearOrder ν] in
private theorem scaled_ones_charpoly [DecidableEq ν] (r : ℝ) (hn : 0 < Fintype.card ν) :
    (r • vecMulVec (fun _ : ν => (1 : ℝ)) (fun _ => 1)).charpoly =
      X ^ (Fintype.card ν - 1) * (X - C ((Fintype.card ν : ℝ) * r)) := by
  rw [← Matrix.smul_vecMulVec, Matrix.charpoly_vecMulVec]
  simp only [dotProduct,Pi.smul_apply,smul_eq_mul,mul_one,sum_const,card_univ,nsmul_eq_mul,
    Polynomial.smul_eq_C_mul]
  conv_lhs =>
    lhs
    rw [← Nat.sub_add_cancel hn,pow_succ]
  ring

/-- The characteristic polynomial of any affine transformation of the
edge-intersection matrix. It also covers eigenvalues that coalesce. -/
theorem incidence_affine_charpoly (u v : ℝ) (hm : 3 ≤ Fintype.card ν) :
    (u • (1 : Matrix (UEdge ν) (UEdge ν) ℝ) +
      v • ((edgeIncidence ν)ᵀ * edgeIncidence ν)).charpoly =
    (X - C u) ^ (Fintype.card ν * (Fintype.card ν - 3) / 2) *
      (X - C (u + v * ((Fintype.card ν : ℝ) - 2))) ^ (Fintype.card ν - 1) *
      (X - C (u + v * (2 * (Fintype.card ν : ℝ) - 2))) := by
  have hcard := unordered_card ν
  have hm' : Fintype.card ν * (Fintype.card ν - 1) =
      Fintype.card ν * (Fintype.card ν - 3) + 2 * Fintype.card ν := by
    conv_lhs => rw [show Fintype.card ν - 1 = Fintype.card ν - 3 + 2 by omega]
    ring
  have hlen : Fintype.card ν ≤ Fintype.card (UEdge ν) := by omega
  have hd : Fintype.card (UEdge ν) - Fintype.card ν =
      Fintype.card ν * (Fintype.card ν - 3) / 2 := by omega
  rw [charpoly_add_scalar, ← Matrix.smul_mul, Matrix.charpoly_mul_comm_of_le _ _ hlen,
    Matrix.mul_smul, incidence_vertex,smul_add,smul_smul,
    charpoly_add_scalar,scaled_ones_charpoly _ (by omega),hd]
  simp only [Polynomial.pow_comp,Polynomial.mul_comp,Polynomial.sub_comp,
    Polynomial.X_comp,Polynomial.C_comp,Polynomial.C_add,Polynomial.C_mul,Polynomial.C_sub]
  rw [map_ofNat]
  ring

end
end SharpPSD
