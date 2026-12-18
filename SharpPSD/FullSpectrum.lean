module

public import SharpPSD.Transfer
public import SharpPSD.WeightedSpanEq
public import SharpPSD.RankSimplex
public import SharpPSD.RankFourth

/-! Appendix A. Both polynomials are computed for the tangent endomorphism
itself. Repeated roots are counted with combined algebraic multiplicity. -/

@[expose] public section
open scoped BigOperators Matrix
open Matrix Polynomial

namespace SharpPSD
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [LinearOrder κ]

/-- The three common blocks in the table, followed by the frame-specific block. -/
def spectrumTable (κ : Type*) [Fintype κ] (n : ℕ) (a : ℝ) (extra : ℝ[X]) : ℝ[X] :=
  let k := Fintype.card κ
  (X - C (constantEigen κ a))^k * X^(k*(k-1)/2) *
    (X+C 2)^(n*(k-1) - (k^2+k-1)) * extra

private theorem assemble [Nonempty ι] [Nonempty κ] {Y : Matrix ι κ ℝ}
    (h : CenteredTight Y) (h3 : ThirdMoment Y) (hk : 2 ≤ Fintype.card κ)
    (hn : Fintype.card κ + 2 < Fintype.card ι) (a : ℝ) (P : ℝ[X])
    (ht : ((-2:ℝ) • fourthOperator Y).charpoly =
      X^(Fintype.card κ * (Fintype.card κ - 1)/2) * (P * (X-C (-2)))) :
    (tangentHessian (frameCost a Y) h.feasible).charpoly =
      spectrumTable κ (Fintype.card ι) a P := by
  let n := Fintype.card ι
  let k := Fintype.card κ
  have hcount : k+k*k + (n*(k-1) - (k^2+k-1)) = n*(k-1)+1 := by
    have hge : k+3 ≤ n := hn
    have hle := Nat.mul_le_mul_right (k-1) hge
    have hk2 : 2 ≤ k := hk
    rw [Nat.mul_sub, mul_one, Nat.add_mul] at hle
    rw [pow_two]
    omega
  have hp : (X + C 2 : ℝ[X]) ≠ 0 := by
    simpa using (Polynomial.X_sub_C_ne_zero (-2:ℝ))
  have H := hessian_polynomial_identity h h3 a
  dsimp only at H
  rw [ht, map_neg, sub_neg_eq_add] at H
  apply mul_left_cancel₀ (pow_ne_zero (k+k*k) hp)
  refine H.trans ?_
  unfold spectrumTable
  dsimp only
  let L := (X+C 2 : ℝ[X])
  let U := (X - C (constantEigen κ a))
  let V := (X : ℝ[X])^(k*(k-1)/2)
  change L^(n*(k-1)) * (U^k * (V * (P * L))) =
    L^(k+k*k) * (U^k * V * L^(n*(k-1)-(k^2+k-1)) * P)
  have he := congrArg (fun i => L^i) hcount
  rw [pow_add L (k+k*k),pow_succ L (n*(k-1))] at he
  linear_combination (- U^k * V * P) * he

theorem simplex_hessian_charpoly [Nonempty κ] (a : ℝ) (hk : 2 ≤ Fintype.card κ) :
    let k := Fintype.card κ
    (tangentHessian (frameCost a (simplexFrame κ)) (simplexFrame_tight κ).feasible).charpoly =
      spectrumTable κ (k*(k+1)) a
        ((X-C (-2 / ((k:ℝ)+1)))^((k+1)*(k-2)/2) * (X-C (-1))^k) := by
  have hi : Nonempty (SimplexEdge κ) :=
    Fintype.card_pos_iff.mp (by rw [simplexEdge_card]; positivity)
  have ht := simplexFrame_tight κ
  have hn := span_size ht (simplexFrame_third κ) hk (simplexFrame_span κ)
  dsimp only
  rw [← simplexEdge_card]
  apply assemble ht (simplexFrame_third κ) hk hn
  simpa only [show (-2:ℝ) / 2 = -1 by norm_num] using simplex_fourth_charpoly (-2) hk

theorem fourth_hessian_charpoly [Nonempty ι] [Nonempty κ] {Y : Matrix ι κ ℝ}
    (h : CenteredTight Y) (h3 : ThirdMoment Y) (h4 : FourthMoment Y)
    (a : ℝ) (hk : 2 ≤ Fintype.card κ) :
    let k := Fintype.card κ
    (tangentHessian (frameCost a Y) h.feasible).charpoly =
      spectrumTable κ (Fintype.card ι) a
        ((X-C (-4 / ((k:ℝ)+2)))^(k*(k+1)/2-1)) := by
  apply assemble h h3 hk (span_size h h3 hk (quadraticSpan_of_fourth h4))
  simpa only [show (2:ℝ) * (-2) = -4 by norm_num] using spherical_fourth_charpoly h4 (-2) hk

end
end SharpPSD
