module

public import SharpPSD.CircleRounding
public import SharpPSD.MomentFrame
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The regular polygon moments used by the width-two sharpness example. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix Real

namespace SharpPSD

noncomputable section

def polygonStep (n : ℕ) : ℝ := 2*π/n

def polygonAngle (n : ℕ) (i : Fin n) : ℝ := i * polygonStep n

def polygonFactor (n : ℕ) : Matrix (Fin n) (Fin 2) ℝ := circleFactor (polygonAngle n)

def polygonRoot (n : ℕ) : ℂ := Complex.exp ((polygonStep n : ℂ) * Complex.I)

theorem polygonRoot_primitive {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (polygonRoot n) n := by
  convert Complex.isPrimitiveRoot_exp n hn using 2
  simp only [polygonRoot, polygonStep, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, div_mul_eq_mul_div]

private theorem root_pow_harmonic {n : ℕ} (m : ℕ) (i : Fin n) :
    (polygonRoot n ^ m) ^ i.val = Complex.exp ((m * polygonAngle n i : ℝ) * Complex.I) := by
  rw [← pow_mul, polygonRoot, ← Complex.exp_nat_mul]
  congr 1
  simp only [polygonAngle, Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_mul]
  ring

theorem polygon_harmonic_zero {n m : ℕ} (hm : 0 < m) (hmn : m < n) :
    (∑ i : Fin n, cos (m * polygonAngle n i)) = 0 ∧
      (∑ i : Fin n, sin (m * polygonAngle n i)) = 0 := by
  have hn : n ≠ 0 := by omega
  have hζ := polygonRoot_primitive hn
  have hne : polygonRoot n ^ m ≠ 1 := by
    intro h
    exact (not_le_of_gt hmn) (Nat.le_of_dvd hm ((hζ.pow_eq_one_iff_dvd m).mp h))
  have hn' : (polygonRoot n ^ m)^n = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hsum : ∑ i : Fin n, (polygonRoot n ^ m) ^ i.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hne, hn', sub_self, zero_div]
  have hp (i : Fin n) : Complex.exp ((m * polygonAngle n i : ℝ) * Complex.I) =
      (cos (m * polygonAngle n i) : ℝ) + (sin (m * polygonAngle n i) : ℝ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  simp only [root_pow_harmonic, hp] at hsum
  have hre := congrArg Complex.re hsum
  have him := congrArg Complex.im hsum
  exact ⟨by simpa only [Complex.re_sum, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
      mul_zero, zero_mul, sub_zero, add_zero] using hre,
    by simpa only [Complex.im_sum, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im, mul_zero, zero_mul,
      mul_one, add_zero, zero_add] using him⟩

private def polygonMoment (n p q : ℕ) : ℝ :=
  ∑ i : Fin n, cos (polygonAngle n i)^p * sin (polygonAngle n i)^q

private theorem polygon_moment_values {n : ℕ} (hn : 4 < n) :
    polygonMoment n 1 0 = 0 ∧ polygonMoment n 0 1 = 0 ∧
    polygonMoment n 2 0 = n/2 ∧ polygonMoment n 1 1 = 0 ∧ polygonMoment n 0 2 = n/2 ∧
    polygonMoment n 3 0 = 0 ∧ polygonMoment n 2 1 = 0 ∧
    polygonMoment n 1 2 = 0 ∧ polygonMoment n 0 3 = 0 ∧
    polygonMoment n 4 0 = 3*n/8 ∧ polygonMoment n 3 1 = 0 ∧
    polygonMoment n 2 2 = n/8 ∧ polygonMoment n 1 3 = 0 ∧ polygonMoment n 0 4 = 3*n/8 := by
  let M := polygonMoment n
  let C := fun i : Fin n => cos (polygonAngle n i)
  let S := fun i : Fin n => sin (polygonAngle n i)
  have hnorm (i : Fin n) : C i ^ 2 + S i ^ 2 = 1 := cos_sq_add_sin_sq _
  have h1 := polygon_harmonic_zero (m := 1) (n := n) (by omega) (by omega)
  have h2 := polygon_harmonic_zero (m := 2) (n := n) (by omega) (by omega)
  have h3 := polygon_harmonic_zero (m := 3) (n := n) (by omega) (by omega)
  have h4 := polygon_harmonic_zero (m := 4) (n := n) (by omega) (by omega)
  have h2c (i : Fin n) : cos (2*polygonAngle n i) = C i ^ 2 - S i ^ 2 := by
    rw [two_mul, cos_add]
    dsimp only [C, S]
    ring
  have h2s (i : Fin n) : sin (2*polygonAngle n i) = 2 * (C i * S i) := by
    rw [two_mul, sin_add]
    dsimp only [C, S]
    ring
  have h3c (i : Fin n) : cos (3*polygonAngle n i) = C i^3 - 3*(C i*S i^2) := by
    rw [show 3*polygonAngle n i = 2*polygonAngle n i+polygonAngle n i by ring, cos_add, h2c, h2s]
    change (C i^2 - S i^2)*C i - 2*(C i*S i)*S i = _
    ring
  have h3s (i : Fin n) : sin (3*polygonAngle n i) = 3*(C i^2*S i) - S i^3 := by
    rw [show 3*polygonAngle n i = 2*polygonAngle n i+polygonAngle n i by ring, sin_add, h2c, h2s]
    change 2*(C i*S i)*C i + (C i^2-S i^2)*S i = _
    ring
  have h4c (i : Fin n) : cos (4*polygonAngle n i) = C i^4 - 6*(C i^2*S i^2) + S i^4 := by
    rw [show 4*polygonAngle n i = 2*polygonAngle n i+2*polygonAngle n i by ring, cos_add, h2c, h2s]
    ring
  have h4s (i : Fin n) : sin (4*polygonAngle n i) = 4*(C i^3*S i) - 4*(C i*S i^3) := by
    rw [show 4*polygonAngle n i = 2*polygonAngle n i+2*polygonAngle n i by ring, sin_add, h2c, h2s]
    ring
  have e10 : M 1 0 = 0 := by simpa [M, polygonMoment] using h1.1
  have e01 : M 0 1 = 0 := by simpa [M, polygonMoment] using h1.2
  have e20_02 : M 2 0 - M 0 2 = 0 := by
    have h := h2.1
    simp only [Nat.cast_ofNat, h2c, sum_sub_distrib] at h
    simpa [M, polygonMoment, C, S] using h
  have e11 : M 1 1 = 0 := by
    have h := h2.2
    simp only [Nat.cast_ofNat, h2s, ← mul_sum] at h
    have hv : 2*M 1 1 = 0 := by simpa [M, polygonMoment, C, S] using h
    linarith
  have e2 : M 2 0 + M 0 2 = n := by
    have h : ∑ i, (C i^2+S i^2) = n := by simp [hnorm]
    rw [sum_add_distrib] at h
    simpa [M, C, S, polygonMoment] using h
  have e3c : M 3 0 - 3*M 1 2 = 0 := by
    have h := h3.1
    simp only [Nat.cast_ofNat, h3c, sum_sub_distrib, ← mul_sum] at h
    simpa [M, polygonMoment, C, S] using h
  have e3s : 3*M 2 1 - M 0 3 = 0 := by
    have h := h3.2
    simp only [Nat.cast_ofNat, h3s, sum_sub_distrib, ← mul_sum] at h
    simpa [M, polygonMoment, C, S] using h
  have e4c : M 4 0 - 6*M 2 2 + M 0 4 = 0 := by
    have h := h4.1
    simp only [Nat.cast_ofNat, h4c, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
    simpa [M, polygonMoment, C, S] using h
  have e4s : 4*M 3 1 - 4*M 1 3 = 0 := by
    have h := h4.2
    simp only [Nat.cast_ofNat, h4s, sum_sub_distrib, ← mul_sum] at h
    simpa [M, polygonMoment, C, S] using h
  have e3n1 : M 3 0 + M 1 2 = M 1 0 := by
    have h (i : Fin n) : C i^3+C i*S i^2 = C i := by
      linear_combination C i * hnorm i
    have hh := congrArg (fun f : Fin n → ℝ => ∑ i, f i) (funext h)
    simpa [M, C, S, polygonMoment, sum_add_distrib] using hh
  have e3n2 : M 2 1 + M 0 3 = M 0 1 := by
    have h (i : Fin n) : C i^2*S i+S i^3 = S i := by
      linear_combination S i * hnorm i
    have hh := congrArg (fun f : Fin n → ℝ => ∑ i, f i) (funext h)
    simpa [M, C, S, polygonMoment, sum_add_distrib] using hh
  have e4n1 : M 4 0 + 2*M 2 2 + M 0 4 = n := by
    have h (i : Fin n) : C i^4+2*(C i^2*S i^2)+S i^4 = 1 := by
      linear_combination (C i^2+S i^2+1) * hnorm i
    have hh := congrArg (fun f : Fin n → ℝ => ∑ i, f i) (funext h)
    simpa [M, C, S, polygonMoment, sum_add_distrib, ← mul_sum] using hh
  have e4n2 : M 4 0 - M 0 4 = M 2 0 - M 0 2 := by
    have h (i : Fin n) : C i^4-S i^4 = C i^2-S i^2 := by
      linear_combination (C i^2-S i^2) * hnorm i
    have hh := congrArg (fun f : Fin n → ℝ => ∑ i, f i) (funext h)
    simpa [M, C, S, polygonMoment, sum_sub_distrib] using hh
  have e4n3 : M 3 1 + M 1 3 = M 1 1 := by
    have h (i : Fin n) : C i^3*S i+C i*S i^3 = C i*S i := by
      linear_combination C i*S i * hnorm i
    have hh := congrArg (fun f : Fin n → ℝ => ∑ i, f i) (funext h)
    simpa [M, C, S, polygonMoment, sum_add_distrib] using hh
  change M 1 0 = 0 ∧ M 0 1 = 0 ∧ M 2 0 = n/2 ∧ M 1 1 = 0 ∧ M 0 2 = n/2 ∧
    M 3 0 = 0 ∧ M 2 1 = 0 ∧ M 1 2 = 0 ∧ M 0 3 = 0 ∧
    M 4 0 = 3*n/8 ∧ M 3 1 = 0 ∧ M 2 2 = n/8 ∧ M 1 3 = 0 ∧ M 0 4 = 3*n/8
  exact ⟨e10, e01, by linarith, e11, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

@[simp] theorem polygonFactor_zero (n : ℕ) (i : Fin n) :
    polygonFactor n i 0 = cos (polygonAngle n i) := by simp [polygonFactor, circleFactor]

@[simp] theorem polygonFactor_one (n : ℕ) (i : Fin n) :
    polygonFactor n i 1 = sin (polygonAngle n i) := by simp [polygonFactor, circleFactor]

set_option maxHeartbeats 1000000 in
/-- Every regular polygon with more than four vertices has the required moments. -/
theorem polygon_moments {n : ℕ} (hn : 4 < n) :
    CenteredTight (polygonFactor n) ∧ ThirdMoment (polygonFactor n) ∧ FourthMoment (polygonFactor n) := by
  obtain ⟨h10,h01,h20,h11,h02,h30,h21,h12,h03,h40,h31,h22,h13,h04⟩ := polygon_moment_values hn
  refine ⟨⟨circleFactor_feasible _, ?_, ?_⟩, ?_, ?_⟩
  · intro j
    fin_cases j
    · simpa [polygonMoment] using h10
    · simpa [polygonMoment] using h01
  · ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.smul_apply, Matrix.one_apply]
    all_goals first
      | simpa [polygonMoment, pow_two, mul_comm] using h20
      | simpa [polygonMoment, pow_two, mul_comm] using h11
      | simpa [polygonMoment, pow_two, mul_comm] using h02
  · intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals
      norm_num [polygonFactor, circleFactor]
      first
      | simpa [polygonMoment, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h30
      | simpa [polygonMoment, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h21
      | simpa [polygonMoment, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h12
      | simpa [polygonMoment, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h03
  · intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
    all_goals
      norm_num [delta, polygonFactor, circleFactor]
      first
      | simpa [polygonMoment, pow_succ, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using h40
      | simpa [polygonMoment, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h31
      | simpa [polygonMoment, pow_succ, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using h22
      | simpa [polygonMoment, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h13
      | simpa [polygonMoment, pow_succ, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using h04

end
end SharpPSD
