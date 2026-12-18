module

public import SharpPSD.MomentFrame

@[expose] public section
open scoped BigOperators Matrix Topology
open Finset Matrix Filter

namespace SharpPSD
noncomputable section
variable {δ ρ : Type*} [Fintype δ] [DecidableEq δ] [Fintype ρ]


/- Contract finite moment tensors with linear forms. -/
omit [DecidableEq δ] in
private theorem take_linear (X : Matrix ρ δ ℝ) (a : δ → ℝ) (f : ρ → ℝ) :
    ∑ i, (X i ⬝ᵥ a) * f i = ∑ j, a j * ∑ i, X i j * f i := by
  simp only [dotProduct, sum_mul, mul_sum]
  rw [sum_comm]
  congr! 2 with j _ i _
  ring

theorem moment2_linear {X : Matrix ρ δ ℝ} (h : CenteredTight X) (a b : δ → ℝ) :
    ∑ i, (X i ⬝ᵥ a) * (X i ⬝ᵥ b) =
      ((Fintype.card ρ : ℝ) / Fintype.card δ) * (a ⬝ᵥ b) := by
  rw [take_linear]
  have hg (j : δ) : ∑ i, X i j * (X i ⬝ᵥ b) =
      ((Fintype.card ρ : ℝ) / Fintype.card δ) * b j := by
    change (Xᵀ *ᵥ (X *ᵥ b)) j = _
    rw [mulVec_mulVec, h.tight, smul_mulVec, one_mulVec]
    rfl
  simp_rw [hg, mul_left_comm (a _) ((Fintype.card ρ : ℝ) / Fintype.card δ), ← mul_sum]
  rfl

private theorem dot_delta (a : δ → ℝ) (j : δ) : ∑ i, a i * delta j i = a j := by
  simp [delta]

theorem moment4_linear {X : Matrix ρ δ ℝ} (h : FourthMoment X) (a b c d : δ → ℝ) :
    ∑ i, (X i ⬝ᵥ a) * (X i ⬝ᵥ b) * (X i ⬝ᵥ c) * (X i ⬝ᵥ d) =
    (Fintype.card ρ : ℝ) / ((Fintype.card δ : ℝ) * ((Fintype.card δ : ℝ) + 2)) *
      ((a ⬝ᵥ b) * (c ⬝ᵥ d) + (a ⬝ᵥ c) * (b ⬝ᵥ d) + (a ⬝ᵥ d) * (b ⬝ᵥ c)) := by
  let q := (Fintype.card ρ : ℝ) / ((Fintype.card δ : ℝ) * ((Fintype.card δ : ℝ) + 2))
  have hd (u v w : δ) :
      ∑ i, X i u * X i v * X i w * (X i ⬝ᵥ d) =
        q * (delta u v * d w + delta u w * d v + delta v w * d u) := by
    simp only [dotProduct, mul_sum]
    rw [sum_comm]
    simp_rw [← mul_assoc, ← sum_mul]
    simp_rw [h u v w]
    by_cases ha : u = v <;> by_cases hb : u = w <;> by_cases hc : v = w <;>
      simp [q, delta, ha, hb, hc, mul_add, add_mul, sum_add_distrib, ite_mul, mul_ite]
  have hc (u v : δ) :
      ∑ i, X i u * X i v * (X i ⬝ᵥ c) * (X i ⬝ᵥ d) =
        q * (delta u v * (c ⬝ᵥ d) + c u * d v + c v * d u) := by
    have e (i : ρ) : X i u * X i v * (X i ⬝ᵥ c) * (X i ⬝ᵥ d) =
        (X i ⬝ᵥ c) * (X i u * X i v * (X i ⬝ᵥ d)) := by ring
    simp_rw [e]
    rw [take_linear]
    simp_rw [mul_left_comm (X _ _) (X _ u * X _ v), ← mul_assoc (X _ u * X _ v), hd]
    simp only [dotProduct, mul_add, mul_sum, delta, mul_ite, ite_mul,
      mul_zero, zero_mul]
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    simp only [mul_left_comm (c _) q, one_mul]
  have hb (u : δ) : ∑ i, X i u * (X i ⬝ᵥ b) * (X i ⬝ᵥ c) * (X i ⬝ᵥ d) =
      q * (b u * (c ⬝ᵥ d) + c u * (b ⬝ᵥ d) + d u * (b ⬝ᵥ c)) := by
    have e (i : ρ) : X i u * (X i ⬝ᵥ b) * (X i ⬝ᵥ c) * (X i ⬝ᵥ d) =
        (X i ⬝ᵥ b) * (X i u * (X i ⬝ᵥ c) * (X i ⬝ᵥ d)) := by ring
    simp_rw [e]
    rw [take_linear]
    simp_rw [← mul_assoc, mul_comm (X _ _) (X _ u), hc]
    simp only [mul_add, sum_add_distrib, mul_left_comm (b _) q, ← mul_sum,
      ← mul_assoc (b _) (delta _ _), ← sum_mul, dot_delta,
      mul_left_comm (b _) (c u), ← mul_assoc (b _) (c _)]
    simp only [dotProduct]
    ring
  simp_rw [mul_assoc]
  rw [take_linear]
  simp_rw [← mul_assoc, hb]
  simp only [mul_add, sum_add_distrib, mul_left_comm (a _) q, ← mul_sum,
    ← mul_assoc (a _) (b _), ← mul_assoc (a _) (c _), ← mul_assoc (a _) (d _), ← sum_mul]
  simp only [q, mul_add, dotProduct]


variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

def draw (U : Matrix ι ι ℝ) (x : ι × κ → ℝ) : Matrix ι κ ℝ :=
  U * (of fun i j => x (i,j))

omit [Fintype κ] [DecidableEq κ] in
/-- Each draw has the required image constraint deterministically. -/
theorem draw_killed (A U : Matrix ι ι ℝ) (x : ι × κ → ℝ) (h : A * U = 0) :
    A * draw U x = 0 := by rw [draw, ← Matrix.mul_assoc, h, Matrix.zero_mul]

private def tensorV (u : ι → ℝ) (y : κ → ℝ) : ι × κ → ℝ :=
  fun p => u p.1 * y p.2

omit [DecidableEq κ] in
private theorem tensor_dot {u : ι → ℝ} (hu : u ⬝ᵥ u = 1) (x y : κ → ℝ) :
    tensorV u x ⬝ᵥ tensorV u y = x ⬝ᵥ y := by
  simp only [tensorV, dotProduct, Fintype.sum_prod_type]
  conv_rhs => rw [← one_mul (∑ i, x i * y i), ← hu]
  simp only [dotProduct, sum_mul, mul_sum]
  rw [sum_comm]
  congr! 2 with i _ j _
  ring

omit [DecidableEq κ] in
private theorem draw_dot (U : Matrix ι ι ℝ) (x : ι × κ → ℝ) (i : ι) (y : κ → ℝ) :
    y ⬝ᵥ draw U x i = x ⬝ᵥ tensorV (U i) y := by
  simp only [draw, dotProduct, tensorV, Matrix.mul_apply, of_apply, mul_sum, Fintype.sum_prod_type]
  rw [sum_comm]
  congr! 2 with j _ l _
  ring

def noiseEnergy (b : κ → ℝ) : ℝ := b ⬝ᵥ b

variable [DecidableEq ι]

set_option maxHeartbeats 1200000 in
theorem noise_moments {X : Matrix ρ (ι × κ) ℝ} (ht : CenteredTight X) (hf : FourthMoment X)
    {U : Matrix ι ι ℝ} (hU : Feasible U) (i : ι) (y : κ → ℝ) (hy : y ⬝ᵥ y = 1) :
    let s := fun l => y ⬝ᵥ draw U (X l) i
    let r := fun l => noiseEnergy (draw U (X l) i)
    let m := (Fintype.card (ι × κ) : ℝ)
    let n := (Fintype.card ρ : ℝ)
    let k := (Fintype.card κ : ℝ)
    (∑ l, r l) = k * (n/m) ∧ (∑ l, s l ^ 2) = n/m ∧
    (∑ l, (6 * s l ^ 2 * r l - 5 * s l ^ 4 - r l ^ 2)) =
      (k - 1) * (3 - k) * (n/(m*(m+2))) := by
  intro s r m n k
  let q := n/(m*(m+2))
  let b := fun l j => draw U (X l) i j
  have hu : U i ⬝ᵥ U i = 1 := hU i
  have two (z : κ → ℝ) :
      ∑ l, (z ⬝ᵥ b l)^2 = n / m * (z ⬝ᵥ z) := by
    simp only [b, sq, draw_dot, moment2_linear ht, tensor_dot hu]; rfl
  have four (z w : κ → ℝ) :
      ∑ l, (z ⬝ᵥ b l)^2 * (w ⬝ᵥ b l)^2 =
        q * ((z ⬝ᵥ z) * (w ⬝ᵥ w) + 2 * (z ⬝ᵥ w)^2) := by
    simp only [b, sq, draw_dot, ← mul_assoc, moment4_linear hf, tensor_dot hu]
    dsimp only [q, n, m]
    ring
  have single_two (j : κ) : ∑ l, b l j ^ 2 = n / m := by
    simpa using two (Pi.single j 1)
  have single_four (j : κ) : ∑ l, s l ^ 2 * b l j ^ 2 = q * (1 + 2 * y j ^ 2) := by
    simpa [s, b, hy] using four y (Pi.single j 1)
  have pair_four (j p : κ) :
      ∑ l, b l j ^ 2 * b l p ^ 2 = q * (1 + (if j=p then 2 else 0)) := by
    by_cases h : j = p
    · subst p; simpa using four (Pi.single j 1) (Pi.single j 1)
    · simpa [h, Ne.symm h, Pi.single_eq_of_ne] using four (Pi.single j 1) (Pi.single p 1)
  have hr (l : ρ) : r l = ∑ j, b l j ^ 2 := by simp only [r, b, noiseEnergy, dotProduct, sq]
  have hsr : ∑ l, s l ^ 2 * r l = q * (k + 2) := by
    simp_rw [hr, mul_sum]
    rw [sum_comm]
    have hy2 : ∑ j, y j ^ 2 = 1 := by simp only [sq]; exact hy
    simp only [single_four, ← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      hy2, mul_one]
    rfl
  have hrr : ∑ l, r l ^ 2 = k * (q * (k+2)) := by
    simp_rw [hr, sq (∑ j, _), sum_mul, mul_sum]
    rw [sum_comm]
    have hrow (j : κ) : ∑ l, ∑ p, b l j ^ 2 * b l p ^ 2 = q * (k+2) := by
      rw [sum_comm]
      simp only [pair_four, ← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
        sum_ite_eq, mem_univ, ite_true, mul_one]
      rfl
    simp only [hrow, sum_const, card_univ, nsmul_eq_mul]
    rfl
  have hss : ∑ l, s l ^ 4 = q * 3 := by
    simp_rw [show ∀ x : ℝ, x ^ 4 = x ^ 2 * x ^ 2 by intro x; ring]
    simpa [hy, show (1:ℝ)+2=3 by norm_num] using four y y
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hr]
    rw [sum_comm]
    simp only [single_two, sum_const, card_univ, nsmul_eq_mul]; rfl
  · exact (two y).trans (by rw [hy, mul_one])
  · simp only [sum_sub_distrib, mul_assoc (6:ℝ), ← mul_sum, hsr, hss, hrr]
    unfold q
    ring

end
end SharpPSD
