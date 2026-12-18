module

public import SharpPSD.LocalMaximum
public import SharpPSD.Geodesic

/-! The locality-gap infimum of the strict rank-(k+1) examples. -/

@[expose] public section

open scoped Matrix

namespace SharpPSD

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem local_maximum_sdp_ratio {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    (hlocal : IsLocalMaxOn (objective Q) {W : Matrix ι κ ℝ | Feasible W} Y)
    (hpos : 0 < sdp Q) :
    ((Fintype.card κ : ℝ)-1)/Fintype.card κ ≤ objective Q Y / sdp Q := by
  have hso := local_maximum_secondOrder hQ.isHermitian hY hlocal
  have hb := curvature_bound hQ hY hk hso.2
  simp only [mul_zero, zero_div, sub_zero] at hb
  exact (le_div_iff₀ hpos).2 hb

theorem local_maximum_binary_ratio {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    (hlocal : IsLocalMaxOn (objective Q) {W : Matrix ι κ ℝ | Feasible W} Y)
    (hpos : 0 < opt Q) :
    ((Fintype.card κ : ℝ)-1)/Fintype.card κ ≤ objective Q Y / opt Q := by
  have h := local_maximum_sdp_ratio hQ hY hk hlocal (hpos.trans_le (opt_le_sdp Q))
  apply (le_div_iff₀ hpos).2
  have hc : 0 ≤ ((Fintype.card κ : ℝ)-1)/Fintype.card κ := by
    have hk' : (2:ℝ) ≤ Fintype.card κ := by exact_mod_cast hk
    exact div_nonneg (by linarith) (by positivity)
  exact (mul_le_mul_of_nonneg_left (opt_le_sdp Q) hc).trans
    ((le_div_iff₀ (hpos.trans_le (opt_le_sdp Q))).mp h)

omit [Fintype ι] [DecidableEq ι] in
/-- Every strictly larger target ratio fails on a finite strict local maximum
of PSD cost rank k+1, with the same binary and SDP values. -/
theorem strict_witness_below {c : ℝ} (hk : 2 ≤ Fintype.card κ)
    (hc : ((Fintype.card κ : ℝ)-1)/Fintype.card κ < c) :
    let Y := momentFrame κ
    ∃ Q : Matrix (MomentRows κ) (MomentRows κ) ℝ,
      Q.PosSemidef ∧ Q.rank = Fintype.card κ + 1 ∧ StrictLocalMaxModulo Q Y ∧
      objective Q Y < sdp Q ∧ 0 < opt Q ∧ opt Q = sdp Q ∧
      objective Q Y / sdp Q < c ∧ objective Q Y / opt Q < c := by
  dsimp
  have hkp : 0 < Fintype.card κ := by omega
  have : Nonempty κ := Fintype.card_pos_iff.mp hkp
  have : Nonempty (MomentRows κ) := Fintype.card_pos_iff.mp (by rw [momentRows_card]; positivity)
  let k : ℝ := Fintype.card κ
  let ρ := (k-1)/k
  let r := (ρ + min c 1)/2
  let a := 1/r
  have hk2 : 2 ≤ k := by change (2:ℝ) ≤ Fintype.card κ; exact_mod_cast hk
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hρ0 : 0 < ρ := div_pos hk1 hk0
  have hρ1 : ρ < 1 := (div_lt_iff₀ hk0).2 (by linarith)
  have hμ : ρ < min c 1 := lt_min hc hρ1
  have hρr : ρ < r := by dsimp [r]; linarith
  have hrμ : r < min c 1 := by dsimp [r]; linarith
  have hr0 : 0 < r := hρ0.trans hρr
  have hr1 : r < 1 := hrμ.trans_le (min_le_right _ _)
  have ha : 1 < a := (lt_div_iff₀ hr0).2 (by simpa using hr1)
  have hab : a < k/(k-1) := by
    have h := (div_lt_iff₀ hk0).mp hρr
    exact (div_lt_div_iff₀ hr0 hk1).2 (by simpa [mul_comm] using h)
  have hY := momentFrame_tight hkp
  have ht := frame_strict_local_maximum hY momentFrame_third (momentFrame_fourth hkp) hk ha hab
  obtain ⟨ho, hs, _⟩ := frameCost_optima hY ha
  have hp : 0 < a := one_pos.trans ha
  refine ⟨frameCost a (momentFrame κ), frameCost_psd hp.le _, frameCost_rank hY hp,
    ht.1, ht.2.1, ?_, ho.trans hs.symm, ?_, ?_⟩
  · rw [ho]
    positivity
  · rw [ht.2.2.1]
    change 1/(1/r) < c
    simpa only [one_div, inv_inv] using hrμ.trans_le (min_le_left _ _)
  · rw [ht.2.2.2]
    change 1/(1/r) < c
    simpa only [one_div, inv_inv] using hrμ.trans_le (min_le_left _ _)

end
end SharpPSD
