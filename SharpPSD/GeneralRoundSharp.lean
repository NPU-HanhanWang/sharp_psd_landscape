module

public import SharpPSD.GeneralRound
public import SharpPSD.Ratios
public import SharpPSD.Certificate

/-! Deterministic spherical approximation. Pick a nearly minimal uniform support
bound. Rotate a low-support direction to every point of a finite net and stack
the copies. A gap above the spherical mean would then improve that bound. -/

@[expose] public section
open MeasureTheory Real
open scoped Matrix RealInnerProductSpace InnerProductSpace
open Finset Matrix

noncomputable section
namespace SharpPSD.Spherical

variable {κ ι α : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [Fintype α]

local notation "E" => EuclideanSpace ℝ κ

structure Design (Y : Matrix ι κ ℝ) : Prop extends CenteredTight Y where
  third : ThirdMoment Y
  fourth : FourthMoment Y
  balanced : ∀ x, valid Y x → ∑ i, cut Y x i = 0

def stack (Y : Matrix ι κ ℝ) (e : α → E ≃ₗᵢ[ℝ] E) : Matrix (α × ι) κ ℝ :=
  of fun p j => e p.1 (row Y p.2) j

omit [Fintype ι] [Fintype α] [DecidableEq κ] in
theorem row_stack (Y : Matrix ι κ ℝ) (e : α → E ≃ₗᵢ[ℝ] E) (p : α) (i : ι) :
    row (stack Y e) (p,i) = e p (row Y i) := rfl

omit [DecidableEq κ] in
private theorem contract (Y : Matrix ι κ ℝ) (u : E) (f : ι → ℝ) :
    (∑ i, f i * ⟪row Y i, u⟫) = ∑ a, (∑ i, f i * Y i a) * u a := by
  simp only [row, PiLp.inner_apply, Real.inner_apply, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

private theorem second_form {Y : Matrix ι κ ℝ} (h : Design Y) (u v : E) :
    (∑ i, ⟪row Y i,u⟫ * ⟪row Y i,v⟫) =
      ((Fintype.card ι : ℝ)/Fintype.card κ) * ⟪u,v⟫ := by
  have hc (a b : κ) : (∑ i, Y i a * Y i b) =
      ((Fintype.card ι : ℝ)/Fintype.card κ) * delta a b := by
    simpa [Matrix.mul_apply, delta, Matrix.one_apply] using congrArg (fun M => M a b) h.tight
  rw [contract Y v, PiLp.inner_apply, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [mul_comm (⟪row Y _,u⟫) (Y _ b), contract Y u, hc]
  simp only [Real.inner_apply]
  simp [delta, ite_mul, mul_ite, mul_assoc]

private theorem third_form {Y : Matrix ι κ ℝ} (h : Design Y) (u v w : E) :
    (∑ i, ⟪row Y i,u⟫ * ⟪row Y i,v⟫ * ⟪row Y i,w⟫) = 0 := by
  rw [contract Y w]
  refine sum_eq_zero fun c _ => ?_
  simp_rw [mul_comm (⟪row Y _,u⟫ * ⟪row Y _,v⟫) (Y _ c),
    ← mul_assoc, contract Y v]
  simp_rw [mul_comm (Y _ c * ⟪row Y _,u⟫) (Y _ _), ← mul_assoc,
    contract Y u, h.third _ _ _]
  simp

set_option maxHeartbeats 750000 in
private theorem fourth_form {Y : Matrix ι κ ℝ} (h : Design Y) (u v w t : E) :
    (∑ i, ⟪row Y i,u⟫ * ⟪row Y i,v⟫ * ⟪row Y i,w⟫ * ⟪row Y i,t⟫) =
      (Fintype.card ι : ℝ)/((Fintype.card κ : ℝ) * (Fintype.card κ + 2 : ℝ)) *
      (⟪u,v⟫ * ⟪w,t⟫ + ⟪u,w⟫ * ⟪v,t⟫ + ⟪u,t⟫ * ⟪v,w⟫) := by
  let A := (Fintype.card ι : ℝ)/((Fintype.card κ : ℝ) * (Fintype.card κ + 2 : ℝ))
  have h₁ (a b c : κ) : (∑ i, Y i a * Y i b * Y i c * ⟪row Y i,u⟫) =
      A * (delta a b * u c + delta a c * u b + u a * delta b c) := by
    rw [contract Y u]
    simp only [h.fourth a b c _, mul_add, add_mul, sum_add_distrib, A]
    simp [delta, ite_mul, mul_ite, mul_comm]
  have h₂ (a b : κ) : (∑ i, Y i a * Y i b * (⟪row Y i,u⟫ * ⟪row Y i,v⟫)) =
      A * (delta a b * ⟪u,v⟫ + u b * v a + u a * v b) := by
    simp_rw [← mul_assoc, contract Y v]
    have hr (i : ι) (c : κ) :
        Y i a * Y i b * ⟪row Y i,u⟫ * Y i c = Y i a * Y i b * Y i c * ⟪row Y i,u⟫ := by ring
    simp_rw [hr, h₁]
    simp only [add_mul, mul_assoc, sum_add_distrib, mul_add, ← mul_sum]
    simp only [PiLp.inner_apply, Real.inner_apply]
    simp [delta, ite_mul, mul_ite]
  have h₃ (a : κ) : (∑ i, Y i a * (⟪row Y i,u⟫ * ⟪row Y i,v⟫ * ⟪row Y i,w⟫)) =
      A * (⟪u,v⟫ * w a + ⟪u,w⟫ * v a + u a * ⟪v,w⟫) := by
    have hr (i : ι) (b : κ) :
        Y i a * (⟪row Y i,u⟫ * ⟪row Y i,v⟫) * Y i b =
        Y i a * Y i b * (⟪row Y i,u⟫ * ⟪row Y i,v⟫) := by ring
    simp_rw [← mul_assoc (Y _ a) _ (⟪row Y _,w⟫), contract Y w, hr, h₂]
    simp_rw [mul_comm (u _) (v a)]
    simp only [mul_add, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, PiLp.inner_apply, Real.inner_apply]
    simp [delta, ite_mul]
    ring_nf
    simp
  rw [contract Y t]
  simp_rw [mul_comm (⟪row Y _,u⟫ * ⟪row Y _,v⟫ * ⟪row Y _,w⟫) (Y _ _), h₃]
  simp_rw [mul_comm (u _) (⟪v,w⟫)]
  simp only [mul_add, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, A, PiLp.inner_apply, Real.inner_apply]
  ring

theorem stack_design {Y : Matrix ι κ ℝ} (h : Design Y) (e : α → E ≃ₗᵢ[ℝ] E) :
    Design (stack Y e) := by
  let b (p : α) (a : κ) : E := (e p).symm (EuclideanSpace.single a 1)
  have he (p : α) (i : ι) (a : κ) : stack Y e (p,i) a = ⟪row Y i,b p a⟫ := by
    simp [b, ← (e p).inner_map_eq_flip, EuclideanSpace.inner_single_right]
    rfl
  have hb (p : α) (a c : κ) : ⟪b p a, b p c⟫ = delta a c := by
    simp [b, LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_single_left,
      delta]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨p,i⟩
    rw [← row_inner, row_stack, (e p).inner_map_map, row_inner, h.feasible i]
  · intro a
    rw [Fintype.sum_prod_type]
    refine sum_eq_zero fun p _ => ?_
    simpa only [he, one_mul, h.centered, zero_mul, sum_const_zero] using
      contract Y (b p a) (fun _ => 1)
  · ext a c
    simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type, he, second_form h,
      hb, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, delta]
    ring
  · intro a c d
    simp only [Fintype.sum_prod_type, he, third_form h, sum_const_zero]
  · intro a c d f
    simp only [Fintype.sum_prod_type, he, fourth_form h, hb, sum_const, card_univ,
      nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
    ring
  · intro x hx
    rw [Fintype.sum_prod_type]
    refine sum_eq_zero fun p _ => ?_
    have hv : valid Y ((e p).symm x) := by
      refine ⟨by simpa using hx.1, fun i => ?_⟩
      rw [← (e p).inner_map_eq_flip, ← row_stack]
      exact hx.2 _
    simpa only [cut, sign, row_stack, LinearIsometryEquiv.inner_map_eq_flip] using
      h.balanced _ hv

private theorem design_nonempty (hk : 2 ≤ Fintype.card κ) : Design (momentFrame κ) := by
  have h := explicit_moment_frame hk
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  let flip : MomentRows κ → MomentRows κ := fun r =>
    r.elim (fun p => Sum.inl ((p.1.1,!p.1.2),p.2)) (fun p => Sum.inr ((fun a => !p.1 a),p.2))
  have hi : Function.Involutive flip := by
    intro i
    cases i <;> simp [flip]
  let e : MomentRows κ ≃ MomentRows κ := ⟨flip,flip,hi,hi⟩
  have he (i : MomentRows κ) : row (momentFrame κ) (e i) = -row (momentFrame κ) i := by
    apply PiLp.ext
    intro a
    change momentFrame κ (flip i) a = -momentFrame κ i a
    cases i with
    | inl p =>
      change axisRow κ (p.1.1,!p.1.2) a = -axisRow κ p.1 a
      simp [axisRow, SharpPSD.sign]
      split_ifs <;> simp_all
    | inr p =>
      change cubeRow κ (fun j => !p.1 j) a = -cubeRow κ p.1 a
      simp [cubeRow, SharpPSD.sign]
      split_ifs <;> simp_all
  intro x hx
  have hf (i : MomentRows κ) : cut (momentFrame κ) x (e i) = -cut (momentFrame κ) x i := by
    have h0 := hx.2 i
    simp only [cut, sign, he, inner_neg_left]
    split_ifs <;> first | norm_num; done | exfalso; apply h0; linarith
  have hsum := e.sum_comp (cut (momentFrame κ) x)
  simp only [hf, sum_neg_distrib] at hsum
  linarith

/-- The unnormalised support function of the signed row sums. -/
def width (Y : Matrix ι κ ℝ) (u : E) := ∑ i, |⟪row Y i, u⟫|

omit [DecidableEq κ] in
private theorem width_lipschitz {Y : Matrix ι κ ℝ} (h : Feasible Y) (u v : E) :
    width Y u ≤ width Y v + (Fintype.card ι : ℝ) * dist u v := by
  unfold width
  rw [dist_eq_norm, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h₁ := abs_real_inner_le_norm (row Y i) (u-v)
  rw [row_unit h, one_mul, inner_sub_right] at h₁
  linarith [abs_sub_abs_le_abs_sub ⟪row Y i,u⟫ ⟪row Y i,v⟫]

omit [DecidableEq κ] in
private theorem low_width [Nonempty ι] [Nonempty κ] {Y : Matrix ι κ ℝ} (h : Feasible Y)
    {m : ℝ} (hm : sphereMu (Fintype.card κ) < m) :
    ∃ u : E, ‖u‖ = 1 ∧ width Y u < (Fintype.card ι : ℝ) * m := by
  have hi (i : ι) : Integrable (fun x => |⟪row Y i,x⟫| * g x) := by
    refine weight_integrable.mono' (by unfold g; fun_prop) (.of_forall fun x => ?_)
    have hg : 0 ≤ g x := by unfold g; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hg]
    simpa [weight, row_unit h] using
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (row Y i) x) hg
  have hW : (∫ x, ∑ i, |⟪row Y i,x⟫| * g x) =
      (Fintype.card ι : ℝ) * (sphereMu (Fintype.card κ) * mass κ) := by
    rw [integral_finsetSum univ (fun i _ => hi i)]
    simp only [abs_inner_integral (row_unit h _), sum_const, card_univ, nsmul_eq_mul]
  by_contra! hn
  have hl (x : E) : ((Fintype.card ι : ℝ) * m) * weight x ≤ ∑ i, |⟪row Y i,x⟫| * g x := by
    by_cases hx : x = 0
    · simp [hx, weight]
    have hp := norm_pos_iff.mpr hx
    have hu := hn (‖x‖⁻¹ • x) (by simp [norm_smul, hp.ne'])
    simp only [width, real_inner_smul_right, abs_mul, abs_inv, abs_of_nonneg hp.le, ← mul_sum] at hu
    rw [← div_eq_inv_mul, le_div_iff₀ hp] at hu
    simpa only [sum_mul, mul_assoc, weight] using
      mul_le_mul_of_nonneg_right hu (show 0 ≤ g x by unfold g; positivity)
  have hc := integral_mono (weight_integrable.const_mul _) (integrable_finsetSum univ (fun i _ => hi i)) hl
  rw [integral_const_mul, hW] at hc
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (not_lt_of_ge hc) (by
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hm mass_pos) hp)

def bounds (κ : Type) [Fintype κ] [DecidableEq κ] : Set ℝ :=
  {m | ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (Y : Matrix ι κ ℝ),
    Design Y ∧ ∀ u, ‖u‖ = 1 → width Y u ≤ (Fintype.card ι : ℝ) * m}

private theorem bounds_nonempty (hk : 2 ≤ Fintype.card κ) : (bounds κ).Nonempty := by
  have h := design_nonempty hk
  have hp : 0 < Fintype.card κ := by omega
  refine ⟨1, MomentRows κ, inferInstance,
    Fintype.card_pos_iff.mp (by rw [momentRows_card]; positivity), momentFrame κ, h, ?_⟩
  intro u hu
  simpa only [sum_const, card_univ, nsmul_eq_mul, width, row_unit h.feasible, hu, one_mul]
    using sum_le_sum (s := univ) (fun i _ => abs_real_inner_le_norm (row (momentFrame κ) i) u)

private theorem bounds_below [Nonempty κ] : BddBelow (bounds κ) := by
  classical
  use 0
  rintro m ⟨ι, hi, hn, Y, h, hs⟩
  let v : E := EuclideanSpace.single (Classical.arbitrary κ) 1
  have h0 : 0 ≤ width Y v := sum_nonneg fun i _ => abs_nonneg _
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  exact nonneg_of_mul_nonneg_right (h0.trans (hs v (by simp [v]))) hp

/-- Deterministic existence form of the uniform approximation (uniform). -/
theorem uniform_design (hk : 2 ≤ Fintype.card κ) {b : ℝ}
    (hb : sphereMu (Fintype.card κ) < b) : b ∈ bounds κ := by
  classical
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hi : sInf (bounds κ) ≤ sphereMu (Fintype.card κ) := by
    by_contra! hgap
    let δ := (sInf (bounds κ) - sphereMu (Fintype.card κ))/3
    have hd : 0 < δ := by unfold δ; linarith
    obtain ⟨t, ht, hf, hcover⟩ :=
      (isCompact_sphere (0 : E) 1).finite_cover_balls hd
    let : Fintype t := hf.fintype
    have hnet (u : E) (hu : ‖u‖ = 1) : ∃ p : t, dist u p.val < δ := by
      have hu' : u ∈ Metric.sphere (0 : E) 1 := by simpa [Metric.mem_sphere] using hu
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (hcover hu')
      obtain ⟨hv', he⟩ := Set.mem_iUnion.mp hv
      exact ⟨⟨v,hv'⟩, he⟩
    obtain ⟨p₀, _⟩ := hnet (EuclideanSpace.single (Classical.arbitrary κ) 1) (by simp)
    have : Nonempty t := ⟨p₀⟩
    have htpos : 0 < (Fintype.card t : ℝ) := by exact_mod_cast Fintype.card_pos
    obtain ⟨m, hm, hlt⟩ := exists_lt_of_csInf_lt (bounds_nonempty hk)
      (lt_add_of_pos_right (sInf (bounds κ)) (div_pos hd htpos))
    have hmin := csInf_le bounds_below hm
    obtain ⟨ι, hi, hn, Y, hY, hsup⟩ := hm
    have hnpos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    obtain ⟨w, hw, hl⟩ := low_width hY.feasible
      (lt_add_of_pos_right (sphereMu (Fintype.card κ)) hd)
    let e (p : t) := (ℝ ∙ (w - p.val))ᗮ.reflection
    have he (p : t) : e p w = p.val := by
      apply Submodule.reflection_sub
      simpa [Metric.mem_sphere, hw] using (show p.val ∈ Metric.sphere (0 : E) 1 from ht p.property).symm
    have improved : m - δ / (Fintype.card t : ℝ) ∈ bounds κ := by
      refine ⟨t × ι, inferInstance, inferInstance, stack Y e, stack_design hY e, ?_⟩
      intro u hu
      obtain ⟨p, hp⟩ := hnet u hu
      have hdist : dist ((e p).symm u) w < δ := by
        rw [← (e p).dist_map, (e p).apply_symm_apply, he]
        exact hp
      have hw' := width_lipschitz hY.feasible ((e p).symm u) w
      have hmore : (Fintype.card ι : ℝ) * δ ≤
          (Fintype.card ι : ℝ) * m - width Y ((e p).symm u) := by
        have h1 : sphereMu (Fintype.card κ) + 3*δ ≤ m := by unfold δ; linarith
        linarith [mul_le_mul_of_nonneg_left h1 hnpos.le, mul_lt_mul_of_pos_left hdist hnpos]
      have hnn (q : t) : 0 ≤ (Fintype.card ι : ℝ) * m - width Y ((e q).symm u) :=
        sub_nonneg.mpr (hsup _ (by simpa using hu))
      have hsum := hmore.trans (single_le_sum (fun q _ => hnn q) (mem_univ p))
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
      simp only [width, Fintype.sum_prod_type, row_stack, LinearIsometryEquiv.inner_map_eq_flip,
        Fintype.card_prod, Nat.cast_mul]
      rw [show (Fintype.card t : ℝ) * Fintype.card ι * (m - δ / Fintype.card t) =
          (Fintype.card t : ℝ) * (Fintype.card ι * m) - Fintype.card ι * δ by field_simp]
      exact le_sub_comm.mp hsum
    linarith [csInf_le bounds_below improved]
  obtain ⟨a, ⟨ι, hi, hn, Y, hY, hs⟩, ha⟩ := exists_lt_of_csInf_lt (bounds_nonempty hk) (hi.trans_lt hb)
  exact ⟨ι, hi, hn, Y, hY, fun u hu => (hs u hu).trans
    (mul_le_mul_of_nonneg_left ha.le (Nat.cast_nonneg _))⟩

omit [DecidableEq κ] in
private theorem mu_pos [Nonempty κ] : 0 < sphereMu (Fintype.card κ) := by
  have hp := Fintype.card_pos (α := κ)
  unfold sphereMu
  exact div_pos (Gamma_pos_of_pos (by positivity))
    (mul_pos (sqrt_pos.mpr pi_pos) (Gamma_pos_of_pos (by positivity)))

omit [DecidableEq κ] in
private theorem cut_value {Y : Matrix ι κ ℝ} {v : ι → ℝ} (hv : ∑ i, v i = 0) (a : ℝ) :
    binaryValue (frameCost a Y) v =
      ((Fintype.card κ : ℝ)/Fintype.card ι) * ‖∑ i, v i • row Y i‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [binaryValue, pairing, frameCost, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    meanProjector, allOnes_apply, frameProjector, vecMulVec_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, row_inner, add_mul, sum_add_distrib]
  rw [show (∑ i, ∑ j, a * (1 / (Fintype.card ι : ℝ) * 1) * (v i * v j)) = 0 by
    simp [← mul_sum, hv], zero_add]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← row_inner, ← row_inner, real_inner_comm]
  ring

theorem best_upper [Nonempty ι] [Nonempty κ] {Y : Matrix ι κ ℝ} (h : Design Y)
    {b : ℝ} (hw : ∀ u, ‖u‖ = 1 → width Y u ≤ (Fintype.card ι : ℝ) * b) (a : ℝ) :
    best (frameCost a Y) Y ≤ (Fintype.card κ : ℝ) * b^2 * Fintype.card ι := by
  obtain ⟨u, hu, he, _⟩ := best_attained (frameCost a Y) h.feasible
  rw [he, cut_value (h.balanced u hu)]
  let z := ∑ i, cut Y u i • row Y i
  have hbase (w : E) : ⟪z,w⟫ ≤ width Y w := by
    simp only [z, width, sum_inner, real_inner_smul_left]
    refine sum_le_sum fun i _ => ?_
    unfold cut sign
    split_ifs
    · simpa using le_abs_self ⟪row Y i,w⟫
    · simpa using neg_le_abs ⟪row Y i,w⟫
  have hz : ‖z‖ ≤ (Fintype.card ι : ℝ) * b := by
    by_cases h0 : z = 0
    · rw [h0, norm_zero]
      exact (show 0 ≤ width Y u from sum_nonneg fun _ _ => abs_nonneg _).trans (hw u hu.1)
    have hp := norm_pos_iff.mpr h0
    have hnorm := (hbase (‖z‖⁻¹ • z)).trans (hw _ (by simp [norm_smul, hp.ne']))
    rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ hp.ne',
      one_mul] at hnorm
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2)
    (by positivity : 0 ≤ (Fintype.card κ : ℝ)/Fintype.card ι)) (le_of_eq ?_)
  field_simp

omit [DecidableEq κ] in
theorem best_le_opt [DecidableEq ι] [Nonempty κ] (Q : Matrix ι ι ℝ)
    {Y : Matrix ι κ ℝ} (hY : Feasible Y) : best Q Y ≤ opt Q := by
  obtain ⟨u, hu, he, _⟩ := best_attained Q hY
  rw [he]
  apply le_csSup
  · exact ⟨sdp Q, fun _ ⟨x, hx, h⟩ => h ▸ pairing_le_sdp Q (binary_mem_elliptope hx)⟩
  · refine ⟨cut Y u, ?_, rfl⟩
    intro i
    unfold cut sign
    split_ifs <;> simp

theorem opt_positive [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hn : Q ≠ 0) :
    0 < opt Q := by
  have : Nonempty ι := by
    by_contra! hi
    exact hn (by ext i; exact isEmptyElim i)
  let Y := (1 : Matrix ι ι ℝ)
  have hY : Feasible Y := by intro i; simp [gram, Y]
  have hp : 0 < objective Q Y := by
    refine (pairing_nonneg hQ (gram_psd Y)).lt_of_ne ?_
    intro h
    exact hn (by simpa [Y] using psd_kill_gram hQ h.symm)
  exact lt_of_lt_of_le (mul_pos (mul_pos (by positivity)
    (pow_pos (mu_pos (κ := ι)) _)) hp) ((best_ge hQ hY).trans (best_le_opt Q hY))

/-- Lower bounds on the two ratios for every nonzero PSD cost and local maximum. -/
theorem local_lower [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hn : Q ≠ 0)
    {Y : Matrix ι κ ℝ} (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    (hl : IsLocalMaxOn (objective Q) {W : Matrix ι κ ℝ | Feasible W} Y) :
    ((Fintype.card κ : ℝ)-1)*sphereMu (Fintype.card κ)^2 ≤ best Q Y / sdp Q ∧
    ((Fintype.card κ : ℝ)-1)*sphereMu (Fintype.card κ)^2 ≤ best Q Y / opt Q := by
  have ho := opt_positive hQ hn
  have hs := ho.trans_le (opt_le_sdp Q)
  obtain ⟨h₁,h₂⟩ := general_rounding_bound hQ hY hk (local_maximum_secondOrder hQ.isHermitian hY hl).2
  simp only [mul_zero, zero_div, sub_zero] at h₂
  have h0 : (2:ℝ) ≤ Fintype.card κ := by exact_mod_cast hk
  have hc := mul_nonneg (by linarith : 0 ≤ (Fintype.card κ : ℝ)-1)
    (sq_nonneg (sphereMu (Fintype.card κ)))
  exact ⟨(le_div_iff₀ hs).mpr (h₂.trans h₁),
    (le_div_iff₀ ho).mpr ((mul_le_mul_of_nonneg_left (opt_le_sdp Q) hc).trans (h₂.trans h₁))⟩

private theorem slightly_positive {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ} (hc : f 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ f δ < c := by
  have ho : IsOpen {δ | δ < 1 ∧ f δ < c} :=
    isOpen_lt continuous_id continuous_const |>.inter (isOpen_lt hf continuous_const)
  have he : ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < δ ∧ δ < 1 ∧ f δ < c := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (ho.mem_nhds (show (0:ℝ) ∈ {δ | δ < 1 ∧ f δ < c} from ⟨zero_lt_one, hc⟩))]
      with δ hd h
    exact ⟨hd,h⟩
  exact he.exists

omit [Fintype ι] in
private theorem strict_implies_local [Fintype ι] {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (h : StrictLocalMaxModulo Q Y) :
    IsLocalMaxOn (objective Q) {W : Matrix ι κ ℝ | Feasible W} Y := by
  obtain ⟨_,U,ho,hy,hm⟩ := h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hy)] with W hw hu
  by_cases hp : objective Q Y ≤ objective Q W
  · exact (hm W hu hw hp).2.le
  · exact le_of_not_ge hp

/-- Sharpness for both ratios. Together with `local_lower`, this is the
infimum characterization for each width, including nonboundary cuts. -/
theorem strict_rounding_witness (hk : 2 ≤ Fintype.card κ) {c : ℝ}
    (hc : ((Fintype.card κ : ℝ)-1)*sphereMu (Fintype.card κ)^2 < c) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (Q : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ),
      Q.PosSemidef ∧ Q ≠ 0 ∧ Q.rank = Fintype.card κ + 1 ∧ StrictLocalMaxModulo Q Y ∧
      IsLocalMaxOn (objective Q) {W : Matrix ι κ ℝ | Feasible W} Y ∧
      0 < opt Q ∧ opt Q = sdp Q ∧ best Q Y / opt Q < c ∧ best Q Y / sdp Q < c := by
  classical
  let k := (Fintype.card κ : ℝ)
  let m := sphereMu (Fintype.card κ)
  have hk' : 2 ≤ k := by unfold k; exact_mod_cast hk
  have hkp : 0 < k := by linarith
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨δ, hd, hd', he⟩ := slightly_positive
    (f := fun d => (k-1+d) * (m+d)^2) (by fun_prop) (c := c) (by simpa [k,m] using hc)
  let a := k/(k-1+δ)
  have hp : 0 < k-1+δ := by linarith
  have ha : 1 < a := (one_lt_div hp).mpr (by linarith)
  have hb : a < k/(k-1) := div_lt_div_of_pos_left hkp (by linarith) (by linarith)
  obtain ⟨ι,hi,hn,Y,hY,hw⟩ := uniform_design hk (lt_add_of_pos_right m hd)
  have hn' : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hap := one_pos.trans ha
  have ht := (frame_strict_local_maximum hY.toCenteredTight hY.third hY.fourth hk ha hb).1
  obtain ⟨ho,hs,_⟩ := frameCost_optima hY.toCenteredTight ha
  have hr := frameCost_rank hY.toCenteredTight hap
  have hne : frameCost a Y ≠ 0 := by
    intro hz
    rw [hz, Matrix.rank_zero] at hr
    omega
  have hratio : best (frameCost a Y) Y / (a * Fintype.card ι) < c := by
    refine (div_lt_iff₀ (mul_pos hap hn')).mpr ((best_upper hY hw a).trans_lt ?_)
    calc
      _ = ((k-1+δ)*(m+δ)^2) * (a * Fintype.card ι) := by
        change k * (m+δ)^2 * Fintype.card ι = _
        unfold a
        field_simp
      _ < _ := mul_lt_mul_of_pos_right he (mul_pos hap hn')
  exact ⟨ι,hi,inferInstance,frameCost a Y,Y,frameCost_psd hap.le _,hne,hr,ht,
    strict_implies_local ht, ho.symm ▸ mul_pos hap hn', ho.trans hs.symm, by rw [ho]; exact hratio,
    by rw [hs]; exact hratio⟩

/-- For each fixed curvature error the final inequality of the paper is
attainable to arbitrarily small error after division by the row count. -/
theorem curvature_rounding_witness (hk : 2 ≤ Fintype.card κ) {τ ε : ℝ} (ht : 0 ≤ τ) (he : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
      (Q : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ),
      Q.PosSemidef ∧ Q.rank = Fintype.card κ + 1 ∧ Feasible Y ∧ ConcaveAt Q Y τ ∧
      (∃ C, Tangent Y C ∧ C ≠ 0 ∧ hessianAction Q Y C = τ • C) ∧
      (best Q Y - (((Fintype.card κ : ℝ)-1)*sphereMu (Fintype.card κ)^2 * sdp Q -
        (Fintype.card κ : ℝ)*sphereMu (Fintype.card κ)^2 * Fintype.card ι * τ / 2)) /
        Fintype.card ι < ε := by
  classical
  let k := (Fintype.card κ : ℝ)
  let m := sphereMu (Fintype.card κ)
  have hk' : 2 ≤ k := by unfold k; exact_mod_cast hk
  have hkp : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨δ,hd,_,hh⟩ := slightly_positive (f := fun d => k*(m+d)^2-k*m^2)
    (by fun_prop) (c := ε) (by simpa using he)
  obtain ⟨ι,hi,hn,Y,hY,hw⟩ := uniform_design hk (lt_add_of_pos_right m hd)
  have hn' : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  let a := k/(k-1)*(1+τ/2)
  have ha : 1 < a := (one_lt_div hk1).mpr (by linarith) |>.trans_le
    (le_mul_of_one_le_right (by positivity) (by linarith))
  have hstep : a * (1 - 1 / k) - 1 = τ/2 := by unfold a; field_simp; ring
  have hm := frame_max_curvature hY.toCenteredTight hY.third hk
    (a := a) (by rw [hstep]; positivity)
  dsimp only at hm
  rw [hstep, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hm
  have hap := one_pos.trans ha
  refine ⟨ι,hi,inferInstance,hn,frameCost a Y,Y,frameCost_psd hap.le _,
    frameCost_rank hY.toCenteredTight hap,hY.feasible,hm.1,hm.2,?_⟩
  rw [(frameCost_optima hY.toCenteredTight ha).2.1]
  let n := (Fintype.card ι : ℝ)
  change (best (frameCost a Y) Y - ((k-1)*m^2*(a*n)-k*m^2*n*τ/2))/n < ε
  rw [show (k-1)*m^2*(a*n)-k*m^2*n*τ/2 = k*m^2*n by unfold a; field_simp; ring]
  apply (div_lt_iff₀ hn').mpr
  have hb : best (frameCost a Y) Y ≤ k*(m+δ)^2*n := best_upper hY hw a
  linarith [mul_lt_mul_of_pos_right hh hn']

end SharpPSD.Spherical
end

