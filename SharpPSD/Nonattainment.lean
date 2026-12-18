module

public import SharpPSD.Quartic
public import SharpPSD.RankClassification
public import SharpPSD.Geodesic

@[expose] public section
open scoped BigOperators Matrix Topology
open Finset Matrix Filter

namespace SharpPSD
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]


omit [DecidableEq ι] [DecidableEq κ] in
private theorem support_bound {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    {Y Z : Matrix ι κ ℝ} (hz : objective Q Z ≤ objective Q Y)
    (L : Matrix ι κ ℝ) (a : ℝ) :
    2*a*pairing Z (Q*L) ≤ pairing L (Q*L) + a^2 * objective Q Y := by
  have hp := pairing_nonneg hQ (gram_psd (L - a • Z))
  rw [← pairing_mul_right, Matrix.mul_sub, Matrix.mul_smul, pairing_sub_right,
    pairing_sub_left, pairing_smul_right, pairing_sub_left, pairing_scale_general,
    pairing_scale_general, pairing_mul_swap hQ.isHermitian L Z,
    pairing_mul_right Q Z] at hp
  unfold objective at *
  nlinarith only [hp, mul_le_mul_of_nonneg_left hz (sq_nonneg a)]
where
  pairing_scale_general (a : ℝ) (U V : Matrix ι κ ℝ) :
      pairing (a • U) V = a * pairing U V := by
    rw [pairing_comm, pairing_smul_right, pairing_comm]

omit [DecidableEq κ] in
private theorem normalized_test {Q : Matrix ι ι ℝ} {Y B : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y)
    (hm : IsLocalMaxOn (objective Q) {W : Matrix ι κ ℝ | Feasible W} Y)
    (hst : Stationary Q Y) {c : ℝ} (hb : (diagonal (multiplier Q Y) - c • Q) * B = 0)
    (β : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∑ i, multiplier Q Y i *
      (2*(1+β*t^2)*rad (Y i ⬝ᵥ B i) (noiseEnergy (B i)) t -
      (1 + (1+c)*t*(Y i ⬝ᵥ B i) + c*noiseEnergy (B i)*t^2) - (1+β*t^2)^2) ≤ 0 := by
  let d := multiplier Q Y
  let f := fun i => rad (Y i ⬝ᵥ B i) (noiseEnergy (B i))
  let Z : ℝ → Matrix ι κ ℝ := fun t => of fun i j => (Y i j + t*B i j) / f i t
  have hf (i : ι) : f i 0 = 1 := by simp [f, rad]
  have hcont (i : ι) : Continuous (f i) := by unfold f rad; fun_prop
  have hz : ContinuousAt Z 0 := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (show ContinuousAt (fun t => Y i j + t * B i j) (0:ℝ) by fun_prop).div
      (hcont i).continuousAt (by rw [hf]; norm_num)
  have hz0 : Z 0 = Y := by ext; simp [Z,hf]
  have hp : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, f i t ≠ 0 :=
    eventually_all.mpr fun i => (hcont i).continuousAt.eventually_ne (by rw [hf]; norm_num)
  have hs (t : ℝ) (i : ι) : ∑ j, (Y i j + t * B i j) * (Y i j + t * B i j) = f i t ^ 2 := by
    have e : ∑ j, (Y i j + t * B i j) * (Y i j + t * B i j) =
        1 + 2*(Y i ⬝ᵥ B i)*t + noiseEnergy (B i)*t^2 := by
      conv_rhs => rw [← hY i]
      simp only [gram_apply, noiseEnergy, dotProduct, sum_mul, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _; ring
    dsimp only [f, rad]
    rw [← e, Real.sq_sqrt (sum_nonneg fun _ _ => mul_self_nonneg _)]
  have hfeas : ∀ᶠ t : ℝ in 𝓝 0, Feasible (Z t) := by
    filter_upwards [hp] with t ht i
    simp only [gram_apply, Z, of_apply, div_mul_div_comm, ← sum_div, hs]
    rw [← sq]
    exact div_self (pow_ne_zero _ (ht i))
  have hnear : Tendsto Z (𝓝 0) (𝓝[{W : Matrix ι κ ℝ | Feasible W}] Y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz0 ▸ hz.tendsto, hfeas⟩
  have hle : ∀ᶠ t in 𝓝 0, objective Q (Z t) ≤ objective Q Y := hnear.eventually hm
  filter_upwards [hp, hle] with t ht hlt
  let L := Y + (c*t) • B
  let a := 1+β*t^2
  have he : Q * L = diagonal d * (Y + t • B) := by
    have hu : diagonal d * Y = Q * Y := sub_eq_zero.mp (by
      rw [← Matrix.sub_mul]; exact hst)
    have hv : diagonal d * B = c • (Q * B) := sub_eq_zero.mp (by
      rw [← Matrix.smul_mul, ← Matrix.sub_mul]; exact hb)
    simp only [L, Matrix.mul_add, Matrix.mul_smul, hu, hv, smul_smul, mul_comm c t]
  have cross : pairing (Z t) (Q*L) = ∑ i, d i * f i t := by
    rw [he, pairing]
    apply sum_congr rfl
    intro i _
    simp only [Z, of_apply, diagonal_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm (_ / f i t) (d i), ← mul_sum, div_mul_eq_mul_div, ← sum_div, hs]
    field_simp [ht i]
  have norm : pairing L (Q*L) =
      ∑ i, d i * (1 + (1+c)*t*(Y i ⬝ᵥ B i) + c*noiseEnergy (B i)*t^2) := by
    rw [he, pairing]
    apply sum_congr rfl
    intro i _
    conv_rhs => rhs; lhs; lhs; rw [← hY i]
    simp only [L, diagonal_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      gram_apply, noiseEnergy, dotProduct, mul_sum, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _; ring
  have h := support_bound hQ hlt L a
  rw [cross, norm, ← sum_multiplier] at h
  simp only [mul_sub, sum_sub_distrib, mul_left_comm (multiplier Q Y _) (2*(1+β*t^2)),
    ← mul_sum, ← sum_mul]
  dsimp only [f, a, d] at h
  linarith

omit [DecidableEq κ] in
theorem local_gain_nonpos {Q : Matrix ι ι ℝ} {Y B : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y)
    (hm : IsLocalMaxOn (objective Q) {W : Matrix ι κ ℝ | Feasible W} Y)
    (hst : Stationary Q Y) {c : ℝ} (hb : (diagonal (multiplier Q Y) - c • Q) * B = 0)
    (β : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∑ i, multiplier Q Y i *
      gain β c (Y i ⬝ᵥ B i) (noiseEnergy (B i)) t ≤ 0 := by
  have h := normalized_test hQ hY hm hst hb β
  have hn := (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).neg).eventually h
  filter_upwards [h,hn] with t hp hm'
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  rw [mul_zero]
  refine le_trans ?_ (show _ ≤ (0:ℝ) by simpa only [add_zero] using add_nonpos hp hm')
  rw [mul_sum, ← sum_add_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  unfold gain symRad
  ring


/-- Theorem 2.3. A finite spherical fourth design on the entries of W
replaces independent samples. It has slightly smaller fourth moments,
and mean_gain handles the resulting coefficient exactly. -/
theorem strict_local_bound {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hne : Q ≠ 0) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    (hm : IsLocalMaxOn (objective Q) {W : Matrix ι κ ℝ | Feasible W} Y) :
    ((Fintype.card κ : ℝ) - 1) / Fintype.card κ * sdp Q < objective Q Y := by
  have hso := local_maximum_secondOrder hQ.isHermitian hY hm
  refine lt_of_le_of_ne (by simpa using curvature_bound hQ hY hk hso.2) ?_
  intro he
  have hdiag (i : ι) : 0 ≤ multiplier Q Y i :=
    hQ.diag_nonneg.trans (multiplier_ge_diag hY hk hso.2 i)
  obtain ⟨i₀,hi₀⟩ : ∃ i, 0 < multiplier Q Y i := by
    by_contra! h
    have hzero : multiplier Q Y = 0 := funext fun i => (h i).antisymm (hdiag i)
    have hn : 0 < ∑ i, multiplier Q Y i := by
      rw [sum_multiplier, ← he]
      have hk' : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hk
      exact mul_pos (div_pos (by linarith) (by linarith)) (nonzero_cost_sdp_pos hQ hne)
    simp [hzero] at hn
  have hi : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  obtain ⟨X,hX,hval,_⟩ := sdp_attained Q
  obtain ⟨U,rfl⟩ := psd_has_gram hX.1
  have hu : Feasible U := hX.2
  have hkill := certificate_equality hQ hY hk hso.2 hu
    (by rw [← he, ← hval]; rfl)
  let W := momentFrame (ι × κ)
  let B := fun l => draw U (W l)
  let m : ℝ := Fintype.card (ι × κ)
  let k : ℝ := Fintype.card κ
  let g := fun (i : ι) l => gain ((k-1)/(2*m)) ((k-1)/k)
    (Y i ⬝ᵥ B l i) (noiseEnergy (B l i))
  have hmk : 2 ≤ Fintype.card (ι × κ) := by
    rw [Fintype.card_prod]
    exact le_trans hk (Nat.le_mul_of_pos_left _ hi)
  obtain ⟨ht,_,hf,hw⟩ := explicit_moment_frame hmk
  have hpos : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i, 0 < ∑ l, g i l t := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨hr,hs,hq⟩ := noise_moments ht hf hu i (Y i) (hY i)
    have hmp : 0 < m := by dsimp only [m]; exact_mod_cast (by omega : 0 < Fintype.card (ι × κ))
    have hnp : (0:ℝ) < Fintype.card (MomentRows (ι × κ)) := by rw [hw]; positivity
    exact mean_gain (fun l => Y i ⬝ᵥ B l i) (fun l => noiseEnergy (B l i))
      hmp (by exact_mod_cast hk : (2:ℝ) ≤ Fintype.card κ) hnp hr hs hq
  have hneg : ∀ᶠ t : ℝ in 𝓝 0, ∀ l, ∑ i, multiplier Q Y i * g i l t ≤ 0 :=
    eventually_all.mpr fun l => local_gain_nonpos hQ hY hm hso.1
      (draw_killed _ U (W l) hkill) _
  obtain ⟨t,hp,hn⟩ := (hpos.and (hneg.filter_mono nhdsWithin_le_nhds)).exists
  have h := sum_nonpos (s := univ) (fun l _ => hn l)
  rw [sum_comm] at h
  simp_rw [← mul_sum] at h
  exact h.not_gt (sum_pos' (fun i _ => mul_nonneg (hdiag i) (hp i).le)
    ⟨i₀, mem_univ _, mul_pos hi₀ (hp i₀)⟩)

end
end SharpPSD
