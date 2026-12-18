module

public import SharpPSD.GeneralRoundSharp
public import SharpPSD.PolygonCuts

/-! The two infima, and agreement of the angular and spherical conventions. -/

@[expose] public section
open MeasureTheory Real Filter
open scoped Matrix RealInnerProductSpace InnerProductSpace Topology
open Finset Matrix

noncomputable section
namespace SharpPSD.Spherical

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]

def ratios (κ : Type) [Fintype κ] (useSDP : Bool) : Set ℝ :=
  {v | ∃ (ι : Type) (_ : Fintype ι) (Q : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ),
    Q.PosSemidef ∧ Q ≠ 0 ∧ Feasible Y ∧
      IsLocalMaxOn (objective Q) {W : Matrix ι κ ℝ | Feasible W} Y ∧
      v = best Q Y / (if useSDP then sdp Q else opt Q)}

/-- Both sharp ratios in Proposition 5.2, over all finite dimensions n. -/
theorem general_infimum (hk : 2 ≤ Fintype.card κ) (useSDP : Bool) :
    sInf (ratios κ useSDP) = ((Fintype.card κ : ℝ)-1)*sphereMu (Fintype.card κ)^2 := by
  classical
  let C := ((Fintype.card κ : ℝ)-1)*sphereMu (Fintype.card κ)^2
  have hu (c : ℝ) (hc : C < c) : ∃ v ∈ ratios κ useSDP, v < c := by
    obtain ⟨ι,hi,hd,Q,Y,hQ,hn,_,hl,hm,_,_,h₁,h₂⟩ := strict_rounding_witness hk hc
    exact ⟨_, ⟨ι,hi,Q,Y,hQ,hn,hl.1,hm,rfl⟩, by cases useSDP <;> assumption⟩
  have hl : IsGLB (ratios κ useSDP) C := by
    constructor
    · rintro v ⟨ι,hi,Q,Y,hQ,hn,hY,hm,rfl⟩
      obtain ⟨h₁,h₂⟩ := local_lower hQ hn hY hk hm
      cases useSDP <;> assumption
    · intro b hb
      by_contra! hc
      obtain ⟨v,hv,hlt⟩ := hu b hc
      exact (not_lt_of_ge (hb hv)) hlt
  obtain ⟨v,hv,_⟩ := hu (C+1) (by linarith)
  exact hl.csInf_eq ⟨v,hv⟩

theorem mu_two : sphereMu 2 = 2/π := by
  unfold sphereMu
  push_cast
  rw [show (2:ℝ)/2 = 1 by norm_num, Real.Gamma_one,
    show ((2:ℝ)+1)/2 = 1/2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  have h : √π * (1/2 * √π) = π/2 := by nlinarith [Real.sq_sqrt pi_pos.le]
  rw [h]
  ring

theorem width_two_infimum (useSDP : Bool) :
    sInf (ratios (Fin 2) useSDP) = 4/π^2 := by
  rw [general_infimum (by simp), Fintype.card_fin, mu_two]
  push_cast
  ring

private def dir (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  row (circleFactor (fun _ : Unit => t)) ()

omit [Fintype ι] in
private theorem inner_dir (θ : ι → ℝ) (i : ι) (t : ℝ) :
    ⟪row (circleFactor θ) i, dir t⟫ = cos (t-θ i) := by
  simp only [dir, row, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two,
    circleFactor, of_apply, cos_sub]
  norm_num
  ring

omit [Fintype ι] in
private theorem cut_dir (θ : ι → ℝ) (t : ℝ) :
    cut (circleFactor θ) (dir t) = circleCut θ t := by
  funext i
  simp only [cut, sign, inner_dir, circleCut, cutSign]

private theorem scan_of_not_tied (θ : ι → ℝ) {t : ℝ} (h : ∀ i, cos (t-θ i) ≠ 0) :
    ∃ s ∈ scanPhases θ, circleCut θ s = circleCut θ t := by
  let p := 2*π
  have hp : 0 < p := by unfold p; positivity
  let n := ⌊t/p⌋
  let v := t - (n:ℝ)*p
  have hv : 0 ≤ v := sub_nonneg.mpr ((le_div_iff₀ hp).mp (Int.floor_le (t/p)))
  have hv' : v < 2*π := by
    have h₁ : t < ((n:ℝ)+1)*p := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
    change v < p
    unfold v
    linarith
  have he (i : ι) : cos (v-θ i) = cos (t-θ i) := by
    rw [show v-θ i = t-θ i - (n:ℝ)*(2*π) by unfold v p; ring, cos_sub_int_mul_two_pi]
  have hnb : ∀ᶠ x in 𝓝 v, ∀ i, cos (x-θ i) ≠ 0 ∧ circleCut θ x i = circleCut θ t i := by
    rw [eventually_all]
    intro i
    have ht : Tendsto (fun x => cos (x-θ i)) (𝓝 v) (𝓝 (cos (v-θ i))) :=
      (continuous_cos.comp (continuous_id.sub continuous_const)).continuousAt
    rw [he] at ht
    rcases (h i).lt_or_gt with hneg | hpos
    · filter_upwards [ht.eventually_lt_const hneg] with x hx
      exact ⟨hx.ne, by simp [circleCut, cutSign, hx.not_ge, hneg.not_ge]⟩
    · filter_upwards [ht.eventually_const_lt hpos] with x hx
      exact ⟨hx.ne', by simp [circleCut, cutSign, hx.le, hpos.le]⟩
  have hs : ∀ᶠ x in 𝓝[>] v, x ∈ scanPhases θ ∧ circleCut θ x = circleCut θ t := by
    filter_upwards [self_mem_nhdsWithin, hnb.filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds hv').filter_mono nhdsWithin_le_nhds] with x hx hi hl
    exact ⟨⟨⟨hv.trans_lt hx,hl⟩,fun i => (hi i).1⟩, funext fun i => (hi i).2⟩
  exact hs.exists

/-- Every admissible hyperplane in dimension two is represented in the open scan,
even when its original parameter equals zero modulo the period. -/
theorem scan_of_valid (θ : ι → ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : valid (circleFactor θ) x) :
    ∃ t ∈ scanPhases θ, circleCut θ t = cut (circleFactor θ) x := by
  let Z : Matrix Unit (Fin 2) ℝ := of fun _ i => x i
  have hZ : Feasible Z := by
    intro i
    rw [← row_inner, real_inner_self_eq_norm_sq, show row Z i = x from rfl, hx.1, one_pow]
  obtain ⟨f,hf⟩ := exists_circle_angles hZ
  have he : dir (f ()) = x := by
    change row (circleFactor f) () = x
    rw [hf]
    rfl
  rw [← he, cut_dir]
  apply scan_of_not_tied
  intro i
  rw [← inner_dir, he]
  exact hx.2 _

/-- The open scan attains the spherical best value. -/
theorem scan_eq_best (θ : ι → ℝ) (Q : Matrix ι ι ℝ) :
    ∃ t ∈ scanPhases θ,
      binaryValue Q (circleCut θ t) = best Q (circleFactor θ) ∧
      ∀ s ∈ scanPhases θ, binaryValue Q (circleCut θ s) ≤ best Q (circleFactor θ) := by
  obtain ⟨x,hx,he,hm⟩ := best_attained Q (circleFactor_feasible θ)
  obtain ⟨t,ht,eq⟩ := scan_of_valid θ hx
  refine ⟨t,ht,by rw [eq,he],fun s hs => ?_⟩
  rw [← cut_dir]
  exact hm _ ⟨row_unit (circleFactor_feasible _) _, fun i => by rw [inner_dir]; exact hs.2 i⟩

/-- Open-scan and sphere notation for both links in (circle). -/
theorem circle_chain [DecidableEq ι] {Q : Matrix ι ι ℝ} {Y : Matrix ι (Fin 2) ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y) {τ : ℝ} (hτ : ConcaveAt Q Y τ) :
    (8/π^2) * objective Q Y ≤ best Q Y ∧
      (4/π^2) * sdp Q - 4 * (Fintype.card ι : ℝ) * τ / π^2 ≤ (8/π^2) * objective Q Y := by
  have h := general_rounding_bound hQ hY (by simp) hτ
  rw [Fintype.card_fin, mu_two] at h
  push_cast at h
  convert h using 3 <;> ring

/-- A one-sided direction specifies how *all* simultaneous ties are resolved. -/
def boundaryCut (θ : ι → ℝ) (t : ℝ) (right : Bool) (i : ι) : ℝ :=
  if cos (t-θ i) = 0 then
    if (if right then sin (t-θ i) < 0 else 0 < sin (t-θ i)) then 1 else -1
  else circleCut θ t i

private theorem boundary_eventually (θ : ι → ℝ) (t : ℝ) (right : Bool) :
    ∀ᶠ s in nhdsWithin t (if right then Set.Ioi t else Set.Iio t),
      ∀ i, cos (s-θ i) ≠ 0 ∧ circleCut θ s i = boundaryCut θ t right i := by
  rw [eventually_all]
  intro i
  by_cases hz : cos (t-θ i) = 0
  · have hs : sin (t-θ i) ≠ 0 := by
      intro h
      simpa [h,hz] using sin_sq_add_cos_sq (t-θ i)
    have he (s : ℝ) : cos (s-θ i) = -(sin (t-θ i) * sin (s-t)) := by
      rw [show s-θ i = t-θ i+(s-t) by ring, cos_add, hz, zero_mul, zero_sub]
    cases right
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (show t-π < t by linarith [pi_pos]))] with s h₁ h₂
      change s < t at h₁
      change t-π < s at h₂
      have hv : sin (s-t) < 0 := by
        rw [← neg_sub t s, sin_neg]
        exact neg_lt_zero.mpr (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      rcases hs.lt_or_gt with hn | hp
      · have hc : cos (s-θ i) < 0 := by rw [he]; exact neg_lt_zero.mpr (mul_pos_of_neg_of_neg hn hv)
        exact ⟨hc.ne, by simp [boundaryCut, hz, circleCut, cutSign, hc.not_ge, hn.not_gt]⟩
      · have hc : 0 < cos (s-θ i) := by rw [he]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hp hv)
        exact ⟨hc.ne', by simp [boundaryCut, hz, circleCut, cutSign, hc.le, hp]⟩
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show t < t+π by linarith [pi_pos]))] with s h₁ h₂
      change t < s at h₁
      change s < t+π at h₂
      have hv : 0 < sin (s-t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rcases hs.lt_or_gt with hn | hp
      · have hc : 0 < cos (s-θ i) := by rw [he]; exact neg_pos.mpr (mul_neg_of_neg_of_pos hn hv)
        exact ⟨hc.ne', by simp [boundaryCut, hz, circleCut, cutSign, hc.le, hn]⟩
      · have hc : cos (s-θ i) < 0 := by rw [he]; exact neg_lt_zero.mpr (mul_pos hp hv)
        exact ⟨hc.ne, by simp [boundaryCut, hz, circleCut, cutSign, hc.not_ge, hp.not_gt]⟩
  · have ht : Tendsto (fun x => cos (x-θ i)) (𝓝 t) (𝓝 (cos (t-θ i))) :=
      (continuous_cos.comp (continuous_id.sub continuous_const)).continuousAt
    rcases lt_or_gt_of_ne hz with hn | hp
    · filter_upwards [(ht.eventually_lt_const hn).filter_mono nhdsWithin_le_nhds] with s hc
      exact ⟨hc.ne, by simp [boundaryCut, hz, circleCut, cutSign, hc.not_ge, hn.not_ge]⟩
    · filter_upwards [(ht.eventually_const_lt hp).filter_mono nhdsWithin_le_nhds] with s hc
      exact ⟨hc.ne', by simp [boundaryCut, hz, circleCut, cutSign, hc.le, hp.le]⟩

/-- Each one-sided limit exists and is already a cut of an open interval. -/
theorem boundary_in_scan (θ : ι → ℝ) (t : ℝ) (right : Bool) :
    Tendsto (circleCut θ) (nhdsWithin t (if right then Set.Ioi t else Set.Iio t))
      (𝓝 (boundaryCut θ t right)) ∧
      ∃ s ∈ scanPhases θ, circleCut θ s = boundaryCut θ t right := by
  have he := boundary_eventually θ t right
  have : NeBot (nhdsWithin t (if right then Set.Ioi t else Set.Iio t)) := by
    cases right <;> simp <;> infer_instance
  obtain ⟨u, hu⟩ := he.exists
  obtain ⟨s,hs,hsu⟩ := scan_of_not_tied θ (t := u) (fun i => (hu i).1)
  exact ⟨tendsto_const_nhds.congr' (he.mono fun x hx => funext fun i => (hx i).2.symm),
    s, hs, hsu.trans (funext fun i => (hu i).2)⟩

section Angular
variable [Nonempty κ]
local notation "E" => EuclideanSpace ℝ κ
local notation "S" => Metric.sphere (0 : E) 1

/-- Integration with respect to normalized spherical area. -/
def angularMean (f : E → ℝ) : ℝ :=
  let σ := (volume : Measure E).toSphere
  (∫ w : S, f w.val ∂σ) / σ.real Set.univ

omit [DecidableEq κ] in
private theorem polar_identity (f : E → ℝ) :
    (∫ x : E, f (‖x‖⁻¹ • x) * weight x) =
      (∫ w : S, f w.val ∂(volume : Measure E).toSphere) *
        ∫ a : Set.Ioi (0:ℝ), a.val * exp (-a.val^2)
          ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) := by
  let F := fun w : S => f w.val
  let R := fun a : Set.Ioi (0:ℝ) => a.val * exp (-a.val^2)
  let m := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  rw [← integral_prod_mul F R, ← m.integral_comp (Homeomorph.measurableEmbedding _)]
  rw [← restrict_compl_singleton (μ := (volume : Measure E)) 0, ← integral_subtype_comap
    (measurableSet_singleton _).compl (fun x : E => f (‖x‖⁻¹ • x) * weight x)]
  simp only [F, R, homeomorphUnitSphereProd_apply_fst_coe,
    homeomorphUnitSphereProd_apply_snd_coe, weight, g, restrict_compl_singleton]

omit [DecidableEq κ] in
theorem angular_identity (f : E → ℝ) :
    angularMean f = (∫ x : E, f (‖x‖⁻¹ • x) * weight x) / mass κ := by
  have hm := polar_identity (κ := κ) (fun _ => 1)
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at hm
  unfold angularMean
  rw [polar_identity, mass, hm]
  have hp := mass_pos (κ := κ)
  unfold mass at hp
  rw [hm] at hp
  exact (mul_div_mul_right _ _ (right_ne_zero_of_mul hp.ne')).symm

omit [DecidableEq κ] in
/-- The constant in (round) really is the first absolute spherical moment. -/
theorem angular_abs {y : E} (hy : ‖y‖ = 1) :
    angularMean (fun w => |⟪y,w⟫|) = sphereMu (Fintype.card κ) := by
  have he (x : E) : |⟪y, ‖x‖⁻¹ • x⟫| * weight x = |⟪y,x⟫| * g x := by
    by_cases hx : x = 0
    · simp [hx]
    have h := norm_pos_iff.mpr hx
    rw [real_inner_smul_right, abs_mul, abs_inv, abs_of_nonneg h.le, weight]
    field_simp
  rw [angular_identity]
  simp only [he, abs_inner_integral hy, mul_div_cancel_right₀ _ (mass_pos (κ := κ)).ne']

omit [DecidableEq κ] [Nonempty κ] in
private theorem proj_def (y x : E) : proj y x = ⟪y,x⟫ / ‖x‖ := rfl

omit [DecidableEq κ] in
theorem angular_second {y z : E} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    angularMean (fun w => ⟪y,w⟫ * ⟪z,w⟫) = ⟪y,z⟫ / Fintype.card κ := by
  have h := mass_pos (κ := κ)
  rw [angular_identity]
  simp only [real_inner_smul_right, ← div_eq_inv_mul, ← proj_def, proj_cross hy hz]
  field_simp

omit [DecidableEq κ] in
theorem angular_cross {y z : E} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    angularMean (fun w => sign y w * ⟪z,w⟫) = ⟪y,z⟫ * sphereMu (Fintype.card κ) := by
  have h := mass_pos (κ := κ)
  have hs (x : E) : sign y (‖x‖⁻¹ • x) = sign y x := by
    by_cases hx : x = 0
    · simp [hx]
    simp [sign, real_inner_smul_right, mul_nonneg_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hx))]
  rw [angular_identity]
  simp only [hs, real_inner_smul_right, ← div_eq_inv_mul, ← proj_def, sign_cross hy hz]
  field_simp

end Angular
end SharpPSD.Spherical
end

