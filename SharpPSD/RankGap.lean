module

public import SharpPSD.Certificate

/-! At the first rank above the threshold, the quotient by the stationary
columns has dimension one. We use the semidefinite form of Q directly,
so inactive indices need not be removed. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem injective_of_nonglobal {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    (hso : SecondOrder Q Y) (hsub : objective Q Y < sdp Q) :
    Function.Injective (Q * Y).mulVec := by
  by_contra hh
  exact hsub.ne (slack_certificate hY
    (cost_rank_dual_slack_or_null hQ hY hk (fun hi => (hh hi).elim) hso))

omit [DecidableEq ι] [DecidableEq κ] in
private theorem no_intersection {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (z : κ → ℝ)
    (hz : Yᵀ *ᵥ ((Q * Y) *ᵥ z) = 0) : (Q * Y) *ᵥ z = 0 := by
  have h : z ⬝ᵥ (Yᵀ *ᵥ ((Q * Y) *ᵥ z)) = 0 := by rw [hz, dotProduct_zero]
  rw [dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec] at h
  rw [← mulVec_mulVec]
  exact hQ.dotProduct_mulVec_zero_iff.mp (by simpa using h)

omit [DecidableEq ι] [DecidableEq κ] in
private theorem missing_column {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hi : Function.Injective (Q * Y).mulVec)
    (hr : Q.rank = Fintype.card κ + 1) :
    ∃ w : ι → ℝ, Q *ᵥ w ≠ 0 ∧ Yᵀ *ᵥ (Q *ᵥ w) = 0 := by
  have hinj : Function.Injective (Yᵀ * (Q * Y)).mulVecLin := by
    intro x y hxy
    change (Yᵀ * (Q * Y)) *ᵥ x = (Yᵀ * (Q * Y)) *ᵥ y at hxy
    apply hi
    apply sub_eq_zero.mp
    rw [← mulVec_sub]
    apply no_intersection hQ
    rw [mulVec_mulVec, mulVec_sub, hxy, sub_self]
  by_contra! hn
  have hrange : LinearMap.range Q.mulVecLin ≤ LinearMap.range (Q * Y).mulVecLin := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective hinj (Yᵀ *ᵥ (Q *ᵥ x))
    change (Yᵀ * (Q * Y)) *ᵥ z = _ at hz
    refine ⟨z, ?_⟩
    change (Q * Y) *ᵥ z = Q *ᵥ x
    by_contra hne
    have hw : Q *ᵥ (Y *ᵥ z - x) ≠ 0 := by rw [mulVec_sub, mulVec_mulVec]; exact sub_ne_zero.mpr hne
    apply hn _ hw
    rw [mulVec_sub, mulVec_mulVec, mulVec_sub, mulVec_mulVec, hz, sub_self]
  have hdim := Submodule.finrank_mono hrange
  rw [LinearMap.finrank_range_of_inj (f := (Q * Y).mulVecLin) hi,
    Module.finrank_fintype_fun_eq_card] at hdim
  change Q.rank ≤ Fintype.card κ at hdim
  omega

omit [DecidableEq ι] [DecidableEq κ] in
theorem rank_one_complement {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hi : Function.Injective (Q * Y).mulVec)
    (hr : Q.rank = Fintype.card κ + 1)
    {w : ι → ℝ} (hw : Q *ᵥ w ≠ 0) (horth : Yᵀ *ᵥ (Q *ᵥ w) = 0) (x : ι → ℝ) :
    ∃ (z : κ → ℝ) (t : ℝ), Q *ᵥ (x - Y *ᵥ z) = t • (Q *ᵥ w) := by
  let S := LinearMap.range (Q * Y).mulVecLin
  let T := Submodule.span ℝ {Q *ᵥ w}
  have hs : S ≤ LinearMap.range Q.mulVecLin := by
    unfold S
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have ht : T ≤ LinearMap.range Q.mulVecLin :=
    (Submodule.span_singleton_le_iff_mem _ _).2 ⟨w, rfl⟩
  have hd : Disjoint S T := by
    apply Submodule.disjoint_span_singleton.mpr
    rintro ⟨z, hz⟩
    change (Q * Y) *ᵥ z = Q *ᵥ w at hz
    rw [← hz]
    exact no_intersection hQ z (by rw [hz, horth])
  have he : S ⊔ T = LinearMap.range Q.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le hs ht)
    have hf := Submodule.finrank_sup_add_finrank_inf_eq S T
    rw [hd.eq_bot, finrank_span_singleton (K := ℝ) hw,
      LinearMap.finrank_range_of_inj (f := (Q * Y).mulVecLin) hi,
      Module.finrank_fintype_fun_eq_card] at hf
    change Q.rank ≤ _
    simp at hf
    omega
  have hmem : Q *ᵥ x ∈ S ⊔ T := by rw [he]; exact ⟨x, rfl⟩
  obtain ⟨_, ⟨z,rfl⟩, u, hu, hz⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hu
  refine ⟨z, t, ?_⟩
  change (Q * Y) *ᵥ z + t • (Q *ᵥ w) = Q *ᵥ x at hz
  rw [mulVec_sub, mulVec_mulVec, ← hz, add_sub_cancel_left]

omit [DecidableEq ι] in
private theorem rankOne_value (v x : ι → ℝ) :
    x ⬝ᵥ (vecMulVec v v *ᵥ x) = (x ⬝ᵥ v)^2 := by
  change quadratic (vecMulVec v v) x = _
  rw [← binaryValue_eq_quadratic]
  simp only [binaryValue, pairing, vecMulVec_apply, dotProduct, pow_two, sum_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

private theorem rankOne_cut_bound {X : Matrix ι ι ℝ} (hX : X ∈ elliptope) (v : ι → ℝ) :
    ∃ s ∈ signVectors, pairing (vecMulVec v v) X ≤ (s ⬝ᵥ v)^2 := by
  let s : ι → ℝ := fun i => if 0 ≤ v i then 1 else -1
  have hs : s ∈ signVectors := by
    intro i
    unfold s
    split <;> simp
  refine ⟨s, hs, ?_⟩
  obtain ⟨U,rfl⟩ := psd_has_gram hX.1
  have hbound (i j : ι) : |gram U i j| ≤ 1 := by
    have hp := sum_nonneg (s := univ) (f := fun a => (U i a + U j a)^2)
      (fun a _ => sq_nonneg _)
    have hm := sum_nonneg (s := univ) (f := fun a => (U i a - U j a)^2)
      (fun a _ => sq_nonneg _)
    simp_rw [add_sq, sum_add_distrib, mul_assoc, ← mul_sum, pow_two] at hp
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum, pow_two] at hm
    have hii := hX.2 i
    have hjj := hX.2 j
    simp only [gram_apply] at hii hjj ⊢
    rw [abs_le]
    constructor <;> linarith
  have hsign (i : ι) : s i * v i = |v i| := by
    unfold s
    split
    · simp [abs_of_nonneg ‹_›]
    · simp [abs_of_neg (not_le.mp ‹_›)]
  simp only [dotProduct, hsign, pow_two, sum_mul, mul_sum, pairing, vecMulVec_apply]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, mul_comm |v j| |v i|]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hbound i j)

omit [DecidableEq ι] in
private theorem q_cauchy {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    {w : ι → ℝ} (hw : 0 < w ⬝ᵥ (Q *ᵥ w)) (x : ι → ℝ) :
    (x ⬝ᵥ (Q *ᵥ w)) ^ 2 ≤ (w ⬝ᵥ (Q *ᵥ w)) * (x ⬝ᵥ (Q *ᵥ x)) := by
  have hs : w ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ w) := by
    simpa using hQ.isHermitian.star_dotProduct_mulVec_comm w x
  let a := w ⬝ᵥ (Q *ᵥ w)
  let b := x ⬝ᵥ (Q *ᵥ w)
  have hn := hQ.dotProduct_mulVec_nonneg (a • x - b • w)
  simp only [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hs, a, b] at hn
  apply le_of_mul_le_mul_left _ hw
  linarith

/-- A one-dimensional upper bound on the indefinite part of the slack. -/
theorem rank_gap_matrix {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    (hr : Q.rank = Fintype.card κ + 1) (hso : SecondOrder Q Y)
    (hi : Function.Injective (Q * Y).mulVec)
    {w : ι → ℝ} (hw : Q *ᵥ w ≠ 0) (horth : Yᵀ *ᵥ (Q *ᵥ w) = 0) :
    (vecMulVec (Q *ᵥ w) (Q *ᵥ w) -
       ((w ⬝ᵥ (Q *ᵥ w)) * (Fintype.card κ : ℝ)) •
         (Q - diagonal (multiplier Q Y))).PosSemidef := by
  let k : ℝ := Fintype.card κ
  let D := diagonal (multiplier Q Y)
  let A := Q - D
  let v := Q *ᵥ w
  let q := w ⬝ᵥ v
  have hq : 0 ≤ q := by simpa [q,v] using hQ.dotProduct_mulVec_nonneg w
  have hD : D.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (by ext; simp)
  have hA : A.IsHermitian := hQ.isHermitian.sub hD
  have hv : (vecMulVec v v).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star v
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hv.isHermitian.sub (hA.smul (show IsSelfAdjoint (q*k) from star_trivial _)))
  intro x
  obtain ⟨z,t,ht⟩ := rank_one_complement hQ hi hr hw horth x
  let y := Y *ᵥ z
  let u := x - y
  change Q *ᵥ u = t • v at ht
  have hAy : A *ᵥ y = 0 := by
    have h := hso.1
    change (D - Q) * Y = 0 at h
    have h' : Q * Y = D * Y := (sub_eq_zero.mp (by simpa only [Matrix.sub_mul] using h)).symm
    rw [show y = Y *ᵥ z from rfl, mulVec_mulVec, show A = Q - D from rfl,
      Matrix.sub_mul, h', sub_self, zero_mulVec]
  have hyx : y ⬝ᵥ (A *ᵥ x) = 0 := by simpa [hAy] using hA.star_dotProduct_mulVec_comm y x
  have hxu : u ⬝ᵥ (A *ᵥ u) = x ⬝ᵥ (A *ᵥ x) := by
    simp [u, mulVec_sub, hAy, sub_dotProduct, hyx]
  have hyv : y ⬝ᵥ v = 0 := by
    have h : z ⬝ᵥ (Yᵀ *ᵥ v) = 0 := by simp [v,horth]
    rw [dotProduct_mulVec, vecMul_transpose] at h
    exact h
  have hu : u ⬝ᵥ v = t*q := by
    have h : u ⬝ᵥ v = w ⬝ᵥ (Q *ᵥ u) := by
      simpa [v] using hQ.isHermitian.star_dotProduct_mulVec_comm u w
    rw [h, ht, dotProduct_smul, smul_eq_mul]
  have hxv : x ⬝ᵥ v = t*q := by simpa only [u,sub_dotProduct,hyv,sub_zero] using hu
  have hk' : 0 < k := by unfold k; exact_mod_cast (by omega : 0 < Fintype.card κ)
  have hcert := (certificate_psd hQ hY hk hso.2).dotProduct_mulVec_nonneg u
  change 0 ≤ u ⬝ᵥ ((D - ((k-1)/k) • Q) *ᵥ u) at hcert
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, ht,
    dotProduct_smul, smul_eq_mul, hu] at hcert
  have hineq : k * (u ⬝ᵥ (A *ᵥ u)) ≤ t^2 * q := by
    rw [show A = Q - D from rfl, sub_mulVec, dotProduct_sub, ht, dotProduct_smul, smul_eq_mul, hu]
    field_simp at hcert
    linarith
  change 0 ≤ x ⬝ᵥ ((vecMulVec v v - (q*k) • A) *ᵥ x)
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, rankOne_value,
    ← hxu, hxv]
  linarith [mul_le_mul_of_nonneg_left hineq hq]

/-- Corollary 3.2. The SDP shortfall is at most OPT divided by the width. -/
theorem cost_rank_binary_gap {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    (hr : Q.rank = Fintype.card κ + 1) (hso : SecondOrder Q Y) :
    sdp Q - objective Q Y ≤ opt Q / Fintype.card κ := by
  have hk' : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (by omega : 0 < Fintype.card κ)
  apply (le_div_iff₀ hk').2
  have hopt (x : ι → ℝ) (hx : x ∈ signVectors) : x ⬝ᵥ (Q *ᵥ x) ≤ opt Q := by
    change quadratic Q x ≤ _
    rw [← binaryValue_eq_quadratic, opt]
    refine le_csSup ?_ ⟨x, hx, rfl⟩
    refine ⟨sdp Q, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact pairing_le_sdp Q (binary_mem_elliptope hs)
  by_cases hg : objective Q Y < sdp Q
  · have hi := injective_of_nonglobal hQ hY hk hso hg
    obtain ⟨w,hw,horth⟩ := missing_column hQ hi hr
    have hq : 0 < w ⬝ᵥ (Q *ᵥ w) := by
      have hn : 0 ≤ w ⬝ᵥ (Q *ᵥ w) := by simpa using hQ.dotProduct_mulVec_nonneg w
      exact hn.lt_of_ne (fun h => hw (hQ.dotProduct_mulVec_zero_iff.mp (by simpa using h.symm)))
    obtain ⟨X,hX,hval,_⟩ := sdp_attained Q
    have hb := pairing_nonneg (rank_gap_matrix hQ hY hk hr hso hi hw horth) hX.1
    rw [pairing_sub_left, pairing_scale, pairing_sub_left, hval, pairing_diagonal] at hb
    simp only [hX.2, mul_one, sum_multiplier] at hb
    obtain ⟨s,hs,hsval⟩ := rankOne_cut_bound hX (Q *ᵥ w)
    apply le_of_mul_le_mul_left _ hq
    linarith [q_cauchy hQ hq s, mul_le_mul_of_nonneg_left (hopt s hs) hq.le]
  · have hn := hQ.dotProduct_mulVec_nonneg (fun _ => 1)
    apply le_trans _ (hopt (fun _ => 1) (fun _ => Or.inr rfl))
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hg)) hk'.le).trans
      (by simpa using hn)

end
end SharpPSD
