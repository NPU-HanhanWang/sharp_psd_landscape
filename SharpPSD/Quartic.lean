module

public import SharpPSD.Certificate
public import SharpPSD.Noise
public import SharpPSD.Geodesic

@[expose] public section
open scoped BigOperators Matrix Topology
open Finset Matrix Filter

namespace SharpPSD
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]


/- A rationalized fourth order remainder. We combine t and -t first.
   No stochastic limit interchange or differentiability at a zero row is needed. -/
def rad (s r t : ℝ) := Real.sqrt (1 + 2*s*t + r*t^2)
def symRad (s r t : ℝ) := rad s r t + rad s r (-t)
def quart (s r t : ℝ) :=
  (2 * ((r^2 - (r - 2*s^2)^2) /
    (rad s r t * rad s r (-t) + 1 + (r - 2*s^2)*t^2)) - (r-s^2)^2) /
    (symRad s r t + 2 + (r-s^2)*t^2)

theorem quart_zero (s r : ℝ) :
    quart s r 0 = (6*s^2*r - 5*s^4 - r^2)/4 := by
  simp [quart, symRad, rad]
  ring

theorem quart_cont (s r : ℝ) : ContinuousAt (quart s r) 0 := by
  unfold quart symRad rad
  fun_prop (disch := norm_num)

theorem symRad_exact (s r : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, symRad s r t = 2 + (r-s^2)*t^2 + quart s r t * t^4 := by
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + 2*s*t + r*t^2 :=
    (show Continuous (fun t : ℝ => 1 + 2*s*t + r*t^2) by fun_prop).continuousAt.eventually
      (Ioi_mem_nhds (by norm_num))
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + 2*s*(-t) + r*(-t)^2 :=
    (show Continuous (fun t : ℝ => 1 + 2*s*(-t) + r*(-t)^2) by fun_prop).continuousAt.eventually
      (Ioi_mem_nhds (by norm_num))
  have h3 : ∀ᶠ t : ℝ in 𝓝 0, 0 < rad s r t * rad s r (-t) + 1 + (r-2*s^2)*t^2 :=
    (show Continuous (fun t : ℝ => rad s r t * rad s r (-t) + 1 + (r-2*s^2)*t^2)
      by unfold rad; fun_prop).continuousAt.eventually (Ioi_mem_nhds (by norm_num [rad]))
  have h4 : ∀ᶠ t : ℝ in 𝓝 0, 0 < symRad s r t + 2 + (r-s^2)*t^2 :=
    (show Continuous (fun t : ℝ => symRad s r t + 2 + (r-s^2)*t^2)
      by unfold symRad rad; fun_prop).continuousAt.eventually (Ioi_mem_nhds (by norm_num [symRad,rad]))
  filter_upwards [h1,h2,h3,h4] with t hp hm hu hv
  have ep : rad s r t ^ 2 = 1 + 2*s*t + r*t^2 := Real.sq_sqrt hp.le
  have em : rad s r (-t) ^ 2 = 1 + 2*s*(-t) + r*(-t)^2 := Real.sq_sqrt hm.le
  have e : rad s r t * rad s r (-t) - 1 - (r - 2*s^2)*t^2 =
      ((r^2 - (r - 2*s^2)^2) / (rad s r t * rad s r (-t) + 1 + (r - 2*s^2)*t^2)) * t^4 := by
    rw [div_mul_eq_mul_div, eq_div_iff hu.ne']
    linear_combination (rad s r (-t))^2 * ep + (1 + 2*s*t + r*t^2) * em
  rw [← sub_eq_iff_eq_add', quart, div_mul_eq_mul_div, eq_div_iff hv.ne']
  unfold symRad
  linear_combination ep + em + 2*e

def gain (β c s r t : ℝ) :=
  (1 + β*t^2) * symRad s r t - (1 + c*r*t^2) - (1 + β*t^2)^2

set_option maxHeartbeats 800000 in
theorem mean_gain {ρ : Type*} [Fintype ρ] (s r : ρ → ℝ) {m k : ℝ}
    (hm : 0 < m) (hk : 2 ≤ k) (hn : 0 < (Fintype.card ρ : ℝ))
    (hr : ∑ l, r l = k * (Fintype.card ρ / m))
    (hs : ∑ l, s l ^ 2 = Fintype.card ρ / m)
    (hq : ∑ l, (6 * s l ^ 2 * r l - 5 * s l ^ 4 - r l ^ 2) =
      (k - 1) * (3 - k) * (Fintype.card ρ/(m*(m+2)))) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < ∑ l, gain ((k-1)/(2*m)) ((k-1)/k) (s l) (r l) t := by
  let β := (k-1)/(2*m)
  let c := (k-1)/k
  let v := fun l t => (1+β*t^2)*quart (s l) (r l) t + β*(r l - s l^2) - β^2
  have hcont : ContinuousAt (fun t => ∑ l, v l t) 0 := by
    have := fun l => quart_cont (s l) (r l)
    unfold v
    fun_prop (disch := apply this)
  have hv : 0 < ∑ l, v l 0 := by
    simp only [v, quart_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, one_mul]
    rw [sum_sub_distrib, sum_add_distrib, ← sum_div, hq, ← mul_sum, sum_sub_distrib,
      hr, hs, sum_const, card_univ, nsmul_eq_mul]
    dsimp only [β]
    field_simp
    nlinarith [mul_pos hn (show 0 < k - 1 by linarith),
      mul_pos (mul_pos hn hm) (show 0 < k - 1 by linarith),
      mul_nonneg hn.le (sq_nonneg (k-1))]
  have ha : ∑ l, (r l - s l^2 - c*r l) = 0 := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, hs, hr]
    have hk0 : 0 < k := by linarith
    dsimp only [c]
    field_simp
    ring
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ l, symRad (s l) (r l) t =
      2 + (r l-s l^2)*t^2 + quart (s l) (r l) t * t^4 :=
    eventually_all.mpr fun l => symRad_exact _ _
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ∑ l, v l t := hcont.eventually (Ioi_mem_nhds hv)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, hp.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t het hpt ht
  have ht0 : t ≠ 0 := ht
  have eq (l : ρ) : gain β c (s l) (r l) t =
      (r l - s l^2 - c*r l)*t^2 + v l t * t^4 := by
    rw [gain, het]
    dsimp only [v]; ring
  change 0 < ∑ l, gain β c (s l) (r l) t
  simp only [eq, sum_add_distrib, ← sum_mul, ha, zero_mul, zero_add]
  exact mul_pos hpt (by positivity)

end
end SharpPSD
