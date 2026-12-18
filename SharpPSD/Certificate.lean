module

public import SharpPSD.Curvature
public import SharpPSD.CostRank
public import SharpPSD.Tangent

@[expose] public section
open scoped BigOperators Matrix Topology
open Finset Matrix Filter

namespace SharpPSD
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def centerRows (Y : Matrix ι κ ℝ) : Matrix ι (κ × κ) ℝ :=
  of fun i ab => projectorEntry (1 / Fintype.card κ) (Y i) ab.1 ab.2

omit [DecidableEq ι] [Fintype ι] in
theorem centerRows_gram {Y : Matrix ι κ ℝ} (hY : Feasible Y)
    (hk : 2 ≤ Fintype.card κ) (i j : ι) :
    gram (centerRows Y) i j = gram Y i j ^ 2 - 1 / Fintype.card κ := by
  simp only [gram_apply, centerRows, of_apply, Fintype.sum_prod_type]
  rw [projector_pair _ _ _ _ (hY i) (hY j)]
  have : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (by omega : 0 < Fintype.card κ)
  field_simp
  ring

omit [DecidableEq ι] in
theorem pairing_scale (a : ℝ) (A X : Matrix ι ι ℝ) :
    pairing (a • A) X = a * pairing A X := by
  simp only [pairing, Matrix.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

/-- The full certificate, dual form tested against *every* PSD matrix.
The Gram factor is unnormalized, hence the factor k−1. -/
theorem certificate_test {Q X : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ} {τ : ℝ}
    (hX : X.PosSemidef) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    (hc : ConcaveAt Q Y τ) :
    pairing Q (X ⊙ gram (centerRows Y)) ≤ ((Fintype.card κ : ℝ) - 1) *
      (pairing (diagonal (multiplier Q Y)) X + τ / 2 * (∑ i, X i i) -
      ((Fintype.card κ : ℝ) - 1) / Fintype.card κ * pairing Q X) := by
  obtain ⟨U, rfl⟩ := psd_has_gram hX
  let k : ℝ := Fintype.card κ
  let V := projectedTest U Y
  have hs := sum_le_sum (s := (univ : Finset (ι × κ)))
    (f := fun b => pairing Q (gram (V b)))
    (g := fun b => pairing (diagonal (multiplier Q Y)) (gram (V b)) +
      τ / 2 * ∑ i, gram (V b) i i) (by
      intro b _
      have h := hc (V b) (projectedTest_tangent U hY b)
      rw [hessianForm, slack, pairing_sub_left, normSq_eq_sum_gram_diag] at h
      linarith)
  have hd (i : ι) : ∑ b, gram (V b) i i = (k - 1) * gram U i i := by
    dsimp only [V]
    rw [projectedTest_gram_sum U hY, hY i]
    dsimp [k]
    ring
  have hn : ∑ b, ∑ i, gram (V b) i i = (k-1) * ∑ i, gram U i i := by
    rw [sum_comm]
    simp only [hd, mul_sum]
  have hm (d : ι → ℝ) : ∑ b, pairing (diagonal d) (gram (V b)) =
      (k-1) * pairing (diagonal d) (gram U) := by
    simp_rw [pairing_diagonal]
    rw [sum_comm]
    simp_rw [← mul_sum, hd, mul_left_comm (d _) (k-1), ← mul_sum]
  have hu : ∑ b, pairing Q (gram (V b)) =
      (k-1) * ((k-1)/k * pairing Q (gram U)) +
      pairing Q (gram U ⊙ gram (centerRows Y)) := by
    rw [sum_pairing_gram]
    dsimp only [V]
    simp only [projectedTest_gram_sum U hY, pairing, hadamard_apply,
      centerRows_gram hY hk, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp [k]
    have : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (by omega : 0 < Fintype.card κ)
    field_simp
    ring
  rw [hu, sum_add_distrib, hm, ← mul_sum, hn] at hs
  dsimp only [k] at hs
  linarith

theorem certificate_psd {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ) (hc : ConcaveAt Q Y 0) :
    (diagonal (multiplier Q Y) - (((Fintype.card κ : ℝ) - 1) / Fintype.card κ) • Q).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_diagonal_of_self_adjoint _ (by ext; simp)).sub
      (by rw [IsHermitian, conjTranspose_smul, star_trivial, hQ.isHermitian.eq])) ?_
  intro x
  have hx : (vecMulVec x x).PosSemidef := by simpa using Matrix.posSemidef_vecMulVec_self_star x
  have h := (pairing_nonneg hQ (hx.hadamard (gram_psd (centerRows Y)))).trans
    (certificate_test hx hY hk hc)
  have hk' : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hk
  have hh := nonneg_of_mul_nonneg_right h (show (0 : ℝ) < Fintype.card κ - 1 by linarith)
  simp only [star_trivial]
  rw [← show ∀ A : Matrix ι ι ℝ, binaryValue A x = x ⬝ᵥ (A *ᵥ x) from
    fun A => binaryValue_eq_quadratic A x, binaryValue, pairing_sub_left, pairing_scale]
  simpa using hh

omit [DecidableEq ι] [DecidableEq κ] in
theorem psd_kill_gram {A : Matrix ι ι ℝ} {U : Matrix ι κ ℝ}
    (hA : A.PosSemidef) (h : pairing A (gram U) = 0) : A * U = 0 := by
  have hh : pairing A (gram U) = ∑ b, quadratic A (U.col b) := by
    simp only [← binaryValue_eq_quadratic, binaryValue, pairing, gram_apply, mul_sum, vecMulVec_apply, col]
    symm
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    exact sum_comm
  rw [hh] at h
  have hn (b : κ) : 0 ≤ quadratic A (U.col b) := by
    simpa [quadratic] using hA.dotProduct_mulVec_nonneg (U.col b)
  ext i j
  have hb : quadratic A (U.col j) = 0 := le_antisymm
    (h ▸ single_le_sum (fun c _ => hn c) (mem_univ j)) (hn j)
  have hz : A *ᵥ U.col j = 0 :=
    hA.dotProduct_mulVec_zero_iff.mp (by simpa [quadratic] using hb)
  exact congrFun hz i

theorem certificate_equality {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ) (hc : ConcaveAt Q Y 0)
    {μ : Type*} [Fintype μ] {U : Matrix ι μ ℝ} (hU : Feasible U)
    (he : objective Q Y = ((Fintype.card κ : ℝ) - 1) / Fintype.card κ * objective Q U) :
    (diagonal (multiplier Q Y) - (((Fintype.card κ : ℝ) - 1) / Fintype.card κ) • Q) * U = 0 := by
  apply psd_kill_gram (certificate_psd hQ hY hk hc)
  simp only [pairing_sub_left, pairing_diagonal, hU _, mul_one, sum_multiplier, pairing_scale]
  exact sub_eq_zero.mpr he

theorem certificate_sign {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ) (hc : ConcaveAt Q Y 0)
    {s : ι → ℝ} (hs : s ∈ signVectors)
    (he : objective Q Y = ((Fintype.card κ : ℝ) - 1) / Fintype.card κ * binaryValue Q s) :
    pairing Q (vecMulVec s s ⊙ gram (centerRows Y)) = 0 := by
  have hx := binary_mem_elliptope hs
  refine le_antisymm ?_ (pairing_nonneg hQ (hx.1.hadamard (gram_psd _)))
  have h := certificate_test hx.1 hY hk hc
  simp only [pairing_diagonal, hx.2, mul_one, sum_multiplier, he, binaryValue,
    zero_div, zero_mul, add_zero, sub_self, mul_zero] at h
  exact h

end
end SharpPSD
