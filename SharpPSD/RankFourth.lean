module

public import SharpPSD.FourthOperator
public import SharpPSD.RankIncidence

/-! Appendix A. Characteristic polynomial for a spherical fourth moment
frame. We use a rectangular factorization through unordered coordinate
pairs and then a rank-one characteristic polynomial. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix Polynomial

namespace SharpPSD
noncomputable section

namespace SphericalCoordinates

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

abbrev SymPair (κ : Type*) [LinearOrder κ] := {p : κ × κ // p.1 ≤ p.2}

def sorted (p : κ × κ) : SymPair κ :=
  ⟨(min p.1 p.2, max p.1 p.2), min_le_max⟩

omit [Fintype κ] in
private theorem sorted_id (p : SymPair κ) : sorted p.val = p := by
  apply Subtype.ext
  simp [sorted,min_eq_left p.property,max_eq_right p.property]

omit [Fintype κ] in
private theorem sorted_swap (p : SymPair κ) : sorted p.val.swap = p := by
  apply Subtype.ext
  simp [sorted,min_eq_right p.property,max_eq_left p.property]

private theorem dimensions (κ : Type*) [Fintype κ] [LinearOrder κ] :
    Fintype.card (SymPair κ) = Fintype.card κ * (Fintype.card κ + 1) / 2 ∧
    Fintype.card (SymPair κ) ≤ Fintype.card (κ × κ) ∧
    Fintype.card (κ × κ) - Fintype.card (SymPair κ) =
      Fintype.card κ * (Fintype.card κ - 1) / 2 := by
  let e : SymPair κ ≃ {p : κ × κ // ¬ p.1 < p.2} :=
    ⟨fun p => ⟨p.val.swap,not_lt.mpr p.property⟩,
      fun p => ⟨p.val.swap,not_lt.mp p.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have hd := Fintype.card_congr e
  rw [Fintype.card_subtype_compl] at hd
  change Fintype.card (SymPair κ) = Fintype.card (κ × κ) - Fintype.card (UEdge κ) at hd
  have h := unordered_card κ
  have hle : Fintype.card κ ≤ Fintype.card κ * Fintype.card κ := by
    by_cases h0 : Fintype.card κ = 0
    · simp [h0]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
  rw [Fintype.card_prod] at hd ⊢
  rw [Nat.mul_sub,mul_one] at h
  rw [Nat.mul_add,Nat.mul_sub,mul_one]
  omega

private def diagPair (i : κ) : SymPair κ := ⟨(i,i),le_rfl⟩

private theorem diag_sum (q : SymPair κ) :
    ∑ i : κ, delta (diagPair i) q = delta q.val.1 q.val.2 := by
  have h (i : κ) : delta (diagPair i) q =
      if q.val.1 = i then delta q.val.1 q.val.2 else 0 := by
    rw [delta]
    have hiff : diagPair i = q ↔ q.val.1 = i ∧ q.val.1 = q.val.2 := by
      constructor
      · rintro rfl
        exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,h⟩
        exact Subtype.ext (Prod.ext rfl h)
    simp only [hiff,delta]
    split_ifs <;> grind
  simp [h]

private def trVec (p : SymPair κ) := delta p.val.1 p.val.2

private theorem trace_norm (κ : Type*) [Fintype κ] [LinearOrder κ] :
    (trVec (κ := κ)) ⬝ᵥ trVec = Fintype.card κ := by
  rw [dotProduct]
  calc
    _ = ∑ q : SymPair κ, ∑ i : κ, delta (diagPair i) q := by
      apply sum_congr rfl
      intro q _
      rw [diag_sum]
      simp [trVec,delta]
    _ = _ := by rw [sum_comm]; simp [delta]

private def expandSym (κ : Type*) [LinearOrder κ] : Matrix (κ × κ) (SymPair κ) ℝ :=
  of fun p q => delta (sorted p) q

private theorem expand_diag (q : SymPair κ) :
    (∑ i, expandSym κ (i,i) q) = trVec q := by
  simpa [expandSym,sorted,diagPair,trVec] using diag_sum q

private theorem expand_component (p q : SymPair κ) :
    ∑ i, ∑ j, (delta p.val.1 p.val.2 * delta i j +
      delta p.val.1 i * delta p.val.2 j + delta p.val.1 j * delta p.val.2 i) *
      expandSym κ (i,j) q =
      2 * (if p = q then 1 else 0) + trVec p * trVec q := by
  have h (i : κ) : ∑ j, (delta p.val.1 p.val.2 * delta i j +
      delta p.val.1 i * delta p.val.2 j + delta p.val.1 j * delta p.val.2 i) *
      expandSym κ (i,j) q = trVec p * expandSym κ (i,i) q +
      delta p.val.1 i * expandSym κ (i,p.val.2) q +
      delta p.val.2 i * expandSym κ (i,p.val.1) q := by
    simp only [add_mul,mul_comm (delta p.val.1 _) (delta p.val.2 i),mul_assoc,
      sum_add_distrib,← mul_sum,trVec]
    simp [delta]
  simp only [h,sum_add_distrib,← mul_sum,expand_diag]
  have ha : expandSym κ (p.val.1,p.val.2) q = delta p q := by
    change delta (sorted p.val) q = _
    rw [sorted_id]
  have hb : expandSym κ (p.val.2,p.val.1) q = delta p q := by
    change delta (sorted p.val.swap) q = _
    rw [sorted_swap]
  simp [delta,ha,hb]
  split <;> ring

variable {ι : Type*} [Fintype ι] [Nonempty ι] {Y : Matrix ι κ ℝ}

private def restrictRows (Y : Matrix ι κ ℝ) (r : ℝ) : Matrix (SymPair κ) (κ × κ) ℝ :=
  (r • fourthOperator Y).submatrix Subtype.val id

omit [Nonempty ι] in
private theorem factor (Y : Matrix ι κ ℝ) (r : ℝ) :
    r • fourthOperator Y = expandSym κ * restrictRows Y r := by
  ext p q
  rw [Matrix.mul_apply]
  simp [expandSym,delta,restrictRows]
  rcases le_total p.1 p.2 with hp|hp
  · simp [sorted,min_eq_left hp,max_eq_right hp]
  · simp [sorted,min_eq_right hp,max_eq_left hp,fourthOperator,mul_comm (Y _ p.2)]

private theorem swapped (hY : FourthMoment Y) (r : ℝ) (hk : 2 ≤ Fintype.card κ) :
    restrictRows Y r * expandSym κ =
      (2*r / ((Fintype.card κ : ℝ)+2)) • 1 +
      (r / ((Fintype.card κ : ℝ)+2)) • vecMulVec trVec trVec := by
  have hk0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (by omega : 0 < Fintype.card κ)
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  ext p q
  have h (a b c d : κ) :
      fourthOperator Y (a,b) (c,d) = 1 / ((Fintype.card κ : ℝ)+2) *
        (delta a b * delta c d + delta a c * delta b d + delta a d * delta b c) := by
    simp only [fourthOperator,of_apply,← mul_assoc]
    rw [hY]
    field_simp
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,smul_eq_mul,
    vecMulVec_apply,Matrix.one_apply]
  have h' (i j : κ) : restrictRows Y r p (i,j) =
      r * fourthOperator Y (p.val.1,p.val.2) (i,j) := rfl
  simp only [h',h,mul_assoc, ← mul_sum,expand_component]
  ring

private theorem tr_charpoly (κ : Type*) [Fintype κ] [LinearOrder κ]
    (r : ℝ) (hn : 0 < Fintype.card (SymPair κ)) :
    (r • vecMulVec (trVec (κ := κ)) trVec).charpoly =
      X ^ (Fintype.card (SymPair κ) - 1) * (X - C (r * (Fintype.card κ : ℝ))) := by
  rw [← Matrix.smul_vecMulVec,Matrix.charpoly_vecMulVec,smul_dotProduct,smul_eq_mul,
    trace_norm,Polynomial.smul_eq_C_mul]
  conv_lhs =>
    lhs
    rw [← Nat.sub_add_cancel hn,pow_succ]
  ring

end SphericalCoordinates

open SphericalCoordinates

/-- Spectral factors of the spherical fourth moment operator, valid for
any real multiplier. The skew block contributes the power of X. -/
theorem spherical_fourth_charpoly {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [LinearOrder κ] {Y : Matrix ι κ ℝ}
    (hY : FourthMoment Y) (r : ℝ) (hk : 2 ≤ Fintype.card κ) :
    let k := Fintype.card κ
    (r • fourthOperator Y).charpoly =
      X ^ (k * (k - 1) / 2) *
        ((X - C (2*r / ((k:ℝ)+2))) ^ (k*(k+1)/2 - 1) * (X - C r)) := by
  intro k
  obtain ⟨hc,hle,hd⟩ := dimensions κ
  have hn : 0 < Fintype.card (SymPair κ) := by
    rw [hc]
    have : 2 ≤ Fintype.card κ * (Fintype.card κ + 1) :=
      hk.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    omega
  rw [SphericalCoordinates.factor,Matrix.charpoly_mul_comm_of_le _ _ hle,swapped hY r hk,
    charpoly_add_scalar, tr_charpoly _ _ hn,hd,hc]
  simp only [Polynomial.mul_comp,Polynomial.sub_comp,Polynomial.C_comp,
    Polynomial.pow_comp,Polynomial.X_comp]
  rw [sub_sub,← map_add,show 2*r / ((Fintype.card κ : ℝ)+2) +
      r / ((Fintype.card κ : ℝ)+2) * Fintype.card κ = r by field_simp; ring]

end
end SharpPSD
