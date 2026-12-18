module

public import SharpPSD.Model

/-! Centered projectors and the curvature bound, following section 2. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def projectorEntry (c : ℝ) (y : κ → ℝ) (a b : κ) : ℝ :=
  (if a = b then c else 0) - y a * y b

theorem sum_projector_mul (u v : κ → ℝ) (c d : ℝ) (a : κ) :
    ∑ b, projectorEntry c u a b * projectorEntry d v a b =
      c * d - c * (v a * v a) - d * (u a * u a) +
        (u a * v a) * ∑ b, u b * v b := by
  calc
    _ = ∑ b, ((if a = b then c*d else 0) - (if a = b then c*(v a*v a) else 0) -
        (if a = b then d*(u a*u a) else 0) + (u a*v a)*(u b*v b)) := by
      apply sum_congr rfl
      intro b _
      by_cases h : a = b
      · subst b
        simp [projectorEntry]
        ring
      · simp [projectorEntry, h]
        ring
    _ = _ := by simp [sum_add_distrib, sum_sub_distrib, ← mul_sum]

theorem projector_pair (u v : κ → ℝ) (c d : ℝ)
    (hu : ∑ a, u a * u a = 1) (hv : ∑ a, v a * v a = 1) :
    ∑ a, ∑ b, projectorEntry c u a b * projectorEntry d v a b =
      (Fintype.card κ : ℝ) * (c*d) - c - d + (∑ a, u a*v a)^2 := by
  simp_rw [sum_projector_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
    sum_const, card_univ, nsmul_eq_mul, hu, hv, mul_one, pow_two]
  ring

theorem projector_is_tangent (u : κ → ℝ) (hu : ∑ a, u a * u a = 1) (b : κ) :
    ∑ a, u a * projectorEntry 1 u a b = 0 := by
  calc
    _ = ∑ a, ((if a = b then u b else 0) - (u a*u a)*u b) := by
      apply sum_congr rfl
      intro a _
      by_cases h : a = b
      · subst a
        simp [projectorEntry]
        ring
      · simp [projectorEntry, h]
        ring
    _ = _ := by simp [sum_sub_distrib, ← sum_mul, hu]

omit [Fintype ι] [DecidableEq ι] in
/-- Centered-projector positivity in Theorem 2.1, for the Gram matrix of the feasible factor. -/
theorem centered_projectors_psd {Y : Matrix ι κ ℝ} (hY : Feasible Y)
    (hk : 0 < Fintype.card κ) :
    (of fun i j => (gram Y i j)^2 - 1 / (Fintype.card κ : ℝ) :
      Matrix ι ι ℝ).PosSemidef := by
  let k : ℝ := Fintype.card κ
  let H : Matrix ι (κ × κ) ℝ :=
    of fun i ab => projectorEntry (1/k) (Y i) ab.1 ab.2
  have hG : gram H = of (fun i j => (gram Y i j)^2 - 1/k) := by
    ext i j
    simp only [gram_apply, of_apply, H, Fintype.sum_prod_type]
    rw [projector_pair _ _ _ _ (hY i) (hY j)]
    have hk' : k ≠ 0 := by
      change (Fintype.card κ : ℝ) ≠ 0
      exact_mod_cast hk.ne'
    change k * (1 / k * (1 / k)) - 1 / k - 1 / k + _ = _
    field_simp
    ring
  exact hG ▸ gram_psd H

omit [DecidableEq ι] in
/-- Schur product estimate in Theorem 2.1, with an arbitrary PSD test matrix. -/
theorem centered_schur_bound {Y : Matrix ι κ ℝ} (hY : Feasible Y)
    (hk : 0 < Fintype.card κ) {Q X : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hX : X.PosSemidef) :
    pairing Q (of fun i j => X i j * (gram Y i j)^2) ≥
      (1 / (Fintype.card κ : ℝ)) * pairing Q X := by
  let k : ℝ := Fintype.card κ
  have hnonneg := pairing_nonneg hQ (hX.hadamard (centered_projectors_psd hY hk))
  have hsplit : pairing Q (X ⊙ of (fun i j => (gram Y i j)^2 - 1/k)) =
      pairing Q (of fun i j => X i j * (gram Y i j)^2) - 1/k * pairing Q X := by
    simp only [pairing, Matrix.hadamard, of_apply, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [hsplit] at hnonneg
  exact sub_nonneg.mp hnonneg

def projectedTest (U : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) (b : ι × κ) :
    Matrix ι κ ℝ := of fun i a => U i b.1 * projectorEntry 1 (Y i) a b.2

omit [Fintype ι] [DecidableEq ι] in
theorem projectedTest_tangent (U : Matrix ι ι ℝ) {Y : Matrix ι κ ℝ}
    (hY : Feasible Y) (b : ι × κ) : Tangent Y (projectedTest U Y b) := by
  intro i
  change ∑ a, Y i a * (U i b.1 * projectorEntry 1 (Y i) a b.2) = 0
  simp_rw [mul_left_comm (Y i _) (U i b.1), ← mul_sum,
    projector_is_tangent (Y i) (hY i), mul_zero]

omit [DecidableEq ι] in
theorem projectedTest_gram_sum (U : Matrix ι ι ℝ) {Y : Matrix ι κ ℝ}
    (hY : Feasible Y) (i j : ι) :
    ∑ b, gram (projectedTest U Y b) i j =
      gram U i j * ((Fintype.card κ : ℝ) - 2 + (gram Y i j)^2) := by
  calc
    _ = (∑ l, U i l * U j l) *
        (∑ a, ∑ p, projectorEntry 1 (Y i) a p * projectorEntry 1 (Y j) a p) := by
      rw [Fintype.sum_prod_type]
      simp only [gram_apply, projectedTest, of_apply]
      rw [sum_mul]
      apply sum_congr rfl
      intro l _
      rw [sum_comm (f := fun p a =>
        U i l * projectorEntry 1 (Y i) a p * (U j l * projectorEntry 1 (Y j) a p))]
      simp only [mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro p _
      ring
    _ = _ := by
      rw [projector_pair _ _ _ _ (hY i) (hY j)]
      simp only [mul_one, gram_apply]
      ring

omit [DecidableEq ι] [DecidableEq κ] in
theorem sum_pairing_gram {β : Type*} [Fintype β] (Q : Matrix ι ι ℝ)
    (V : β → Matrix ι κ ℝ) :
    ∑ b, pairing Q (gram (V b)) = ∑ i, ∑ j, Q i j * (∑ b, gram (V b) i j) := by
  simp only [pairing, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_comm

/-- Theorem 2.1's inequality for any feasible SDP point. -/
theorem curvature_bound_for_feasible {Q X : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hX : X ∈ elliptope) (hY : Feasible Y)
    (hk : 2 ≤ Fintype.card κ) {τ : ℝ} (hτ : ConcaveAt Q Y τ) :
    ((Fintype.card κ : ℝ) - 1) / Fintype.card κ * pairing Q X -
      (Fintype.card ι : ℝ) * τ / 2 ≤ objective Q Y := by
  obtain ⟨U, rfl⟩ := psd_has_gram hX.1
  let k : ℝ := Fintype.card κ
  have hXdiag (i : ι) : gram U i i = 1 := hX.2 i
  have hYdiag (i : ι) : gram Y i i = 1 := hY i
  have hk1 : 0 < k - 1 := by
    have : (2 : ℝ) ≤ k := by
      change (2 : ℝ) ≤ (Fintype.card κ : ℝ)
      exact_mod_cast hk
    linarith
  have hk0 : 0 < k := by linarith
  have hcurv : ∀ b : ι × κ,
      pairing Q (gram (projectedTest U Y b)) ≤
        pairing (diagonal (multiplier Q Y)) (gram (projectedTest U Y b)) +
          τ / 2 * (∑ i, gram (projectedTest U Y b) i i) := by
    intro b
    have h := hτ _ (projectedTest_tangent U hY b)
    rw [hessianForm, slack, pairing_sub_left, normSq_eq_sum_gram_diag] at h
    linarith
  have hs := sum_le_sum (s := (univ : Finset (ι × κ))) (fun b _ => hcurv b)
  have hnorm : ∑ b : ι × κ, ∑ i, gram (projectedTest U Y b) i i =
      (Fintype.card ι : ℝ) * (k - 1) := by
    rw [sum_comm]
    simp only [projectedTest_gram_sum U hY, hXdiag, hYdiag, one_pow, one_mul, sum_const,
      card_univ, nsmul_eq_mul]
    change (Fintype.card ι : ℝ) * (k - 2 + 1) = _
    ring
  have hdiag : ∑ b : ι × κ, pairing (diagonal (multiplier Q Y)) (gram (projectedTest U Y b)) =
      (k - 1) * objective Q Y := by
    simp_rw [pairing_diagonal]
    rw [sum_comm]
    simp_rw [← mul_sum, projectedTest_gram_sum U hY, hXdiag, hYdiag, one_pow, one_mul]
    rw [← sum_mul, sum_multiplier, mul_comm]
    change (k - 2 + 1) * _ = _
    ring
  have hbilin : ∑ b : ι × κ, pairing Q (gram (projectedTest U Y b)) =
      (k - 2) * pairing Q (gram U) + pairing Q (of fun i j => gram U i j*(gram Y i j)^2) := by
    rw [sum_pairing_gram]
    simp_rw [projectedTest_gram_sum U hY]
    simp only [pairing, of_apply, mul_add, sum_add_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [k]
    ring
  simp only [sum_add_distrib, ← mul_sum] at hs
  rw [hbilin, hdiag, hnorm] at hs
  have hschur := centered_schur_bound hY (by omega : 0 < Fintype.card κ) hQ hX.1
  change 1/k * _ ≤ _ at hschur
  change (k - 1) / k * _ - _ ≤ _
  apply le_of_mul_le_mul_left _ hk1
  have hcoef : (k - 1) * ((k - 1) / k) = k - 2 + 1/k := by
    field_simp
    ring
  rw [mul_sub, ← mul_assoc, hcoef, add_mul]
  linarith

/-- The uniform inequality in Theorem 2.1. -/
theorem curvature_bound {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    {τ : ℝ} (hτ : ConcaveAt Q Y τ) :
    ((Fintype.card κ : ℝ) - 1) / Fintype.card κ * sdp Q -
      (Fintype.card ι : ℝ) * τ / 2 ≤ objective Q Y := by
  obtain ⟨X, hX, hval, _⟩ := sdp_attained Q
  rw [← hval]
  exact curvature_bound_for_feasible hQ hX hY hk hτ

/-- Corollary 2.2. The curvature assumption must hold for the supplied upper bound. -/
theorem upper_certificate {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    {τ : ℝ} (hτ : ConcaveAt Q Y τ) :
    opt Q ≤ sdp Q ∧ sdp Q ≤ (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1) *
      (objective Q Y + (Fintype.card ι : ℝ) * τ / 2) := by
  refine ⟨opt_le_sdp Q, ?_⟩
  have hk2 : (2 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < Fintype.card κ := by linarith
  have hk1 : (0 : ℝ) < (Fintype.card κ : ℝ) - 1 := by linarith
  have h := curvature_bound hQ hY hk hτ
  rw [show (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1) *
      (objective Q Y + (Fintype.card ι : ℝ) * τ / 2) =
    ((Fintype.card κ : ℝ) * (objective Q Y + (Fintype.card ι : ℝ) * τ / 2)) /
      ((Fintype.card κ : ℝ) - 1) by ring]
  apply (le_div_iff₀ hk1).2
  have h' := (div_le_iff₀ hk0).1 (show
      ((Fintype.card κ : ℝ) - 1) * sdp Q / (Fintype.card κ : ℝ) ≤
        objective Q Y + (Fintype.card ι : ℝ) * τ / 2 by
    rw [mul_div_right_comm]
    linarith)
  simpa only [mul_comm] using h'

omit [DecidableEq κ] in
/-- A certified bound can be enlarged, including by truncating it below at zero. -/
theorem concaveAt_mono {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ} {τ τ' : ℝ}
    (h : ConcaveAt Q Y τ) (hle : τ ≤ τ') : ConcaveAt Q Y τ' := by
  intro V hV
  refine (h V hV).trans (mul_le_mul_of_nonneg_right hle ?_)
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg _

omit [DecidableEq κ] in
theorem slack_sub_diagonal {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (b : ι → ℝ) (hY : Feasible Y) :
    slack (Q - diagonal b) Y = slack Q Y := by
  have hd (i : ι) : multiplier (Q - diagonal b) Y i = multiplier Q Y i - b i := by
    simp only [multiplier, Matrix.sub_apply, sub_mul, sum_sub_distrib]
    congr 1
    have hyi : gram Y i i = 1 := hY i
    simp only [diagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, hyi, mul_one]
  have hfun : multiplier (Q - diagonal b) Y = fun i => multiplier Q Y i - b i := funext hd
  rw [slack, slack, hfun, ← diagonal_sub]
  abel

omit [DecidableEq κ] in
theorem objective_sub_diagonal {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (b : ι → ℝ) (hY : Feasible Y) :
    objective (Q - diagonal b) Y = objective Q Y - ∑ i, b i := by
  have hh (i : ι) : gram Y i i = 1 := hY i
  simp only [objective, pairing_sub_left, pairing_diagonal, hh, mul_one]

theorem sdp_sub_diagonal (Q : Matrix ι ι ℝ) (b : ι → ℝ) :
    sdp (Q - diagonal b) = sdp Q - ∑ i, b i := by
  obtain ⟨X, hX, hval, hmax⟩ := sdp_attained Q
  have shift (Z : Matrix ι ι ℝ) (hZ : Z ∈ elliptope) :
      pairing (Q - diagonal b) Z = pairing Q Z - ∑ i, b i := by
    have hd (i : ι) : Z i i = 1 := hZ.2 i
    simp [pairing_sub_left, pairing_diagonal, hd]
  rw [sdp_eq_of_upper hX, shift X hX, hval]
  intro Z hZ
  rw [shift Z hZ, shift X hX, hval]
  exact sub_le_sub_right (hmax Z hZ) _

/-- The refined PSD lower bound in the discussion after Corollary 2.4. -/
theorem shifted_curvature_bound {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (b : ι → ℝ) (hQ : (Q - diagonal b).PosSemidef)
    (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ) {τ : ℝ} (hτ : ConcaveAt Q Y τ) :
    ((Fintype.card κ : ℝ) - 1) / Fintype.card κ * sdp Q +
      (∑ i, b i) / Fintype.card κ - (Fintype.card ι : ℝ) * τ / 2 ≤ objective Q Y := by
  have hc : ConcaveAt (Q - diagonal b) Y τ := by
    simpa only [ConcaveAt, hessianForm, slack_sub_diagonal b hY] using hτ
  have h := curvature_bound hQ hY hk hc
  rw [sdp_sub_diagonal, objective_sub_diagonal b hY] at h
  have hsplit : ((Fintype.card κ : ℝ) - 1) / Fintype.card κ * (sdp Q - ∑ i, b i) =
      ((Fintype.card κ : ℝ) - 1) / Fintype.card κ * sdp Q -
        (∑ i, b i) + (∑ i, b i) / Fintype.card κ := by
    have hpos : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (by omega : 0 < Fintype.card κ)
    field_simp
    ring
  rw [hsplit] at h
  linarith

end
end SharpPSD

