module

public import SharpPSD.Appendix
public import SharpPSD.MatrixBound

@[expose] public section
open scoped BigOperators Matrix Topology
open Finset Matrix Filter Unitary

namespace SharpPSD
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]


/-- Subtracting the actual least eigenvalue, as suggested after Corollary 2.4. -/
theorem least_eigenvalue_bound [Nonempty ι] {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    {τ : ℝ} (hc : ConcaveAt Q Y τ) :
    ∃ σ ∈ Set.range hQ.isHermitian.eigenvalues,
      (∀ i, σ ≤ hQ.isHermitian.eigenvalues i) ∧ 0 ≤ σ ∧
      ((Fintype.card κ : ℝ) - 1) / Fintype.card κ * sdp Q +
        (Fintype.card ι : ℝ) * σ / Fintype.card κ - (Fintype.card ι : ℝ) * τ / 2 ≤
        objective Q Y := by
  let e := hQ.isHermitian.eigenvalues
  obtain ⟨j,_,hm⟩ := exists_min_image univ e univ_nonempty
  have hmin (i : ι) : e j ≤ e i := hm i (mem_univ i)
  refine ⟨e j, ⟨j,rfl⟩, hmin, hQ.eigenvalues_nonneg j, scalar_shift_bound ?_ hY hk hc⟩
  let U := hQ.isHermitian.eigenvectorUnitary
  have he : Q - e j • (1 : Matrix ι ι ℝ) =
      conjStarAlgAut ℝ _ U (diagonal (fun i => e i - e j)) := by
    have hd : diagonal (fun i => e i - e j) =
        diagonal (RCLike.ofReal ∘ e) - e j • (1 : Matrix ι ι ℝ) := by
      ext i l
      by_cases hi : i = l <;> simp [hi]
    rw [hd,map_sub,map_smul,map_one]
    exact congrArg (· - e j • (1 : Matrix ι ι ℝ)) hQ.isHermitian.spectral_theorem
  rw [he, conjStarAlgAut_apply, isUnit_coe.posSemidef_star_right_conjugate_iff]
  exact PosSemidef.diagonal fun i => sub_nonneg.mpr (hmin i)

variable [Nonempty ι] [Nonempty κ] {Y : Matrix ι κ ℝ}

/-- At the critical saddle a tangent Rayleigh quotient can be strictly below
the top eigenvalue, which is zero here. -/
theorem rayleigh_counterexample (h : CenteredTight Y) (h3 : ThirdMoment Y)
    (hk : 2 ≤ Fintype.card κ) (hs : QuadraticSpan Y) :
    let k := (Fintype.card κ : ℝ)
    let Q := frameCost (k/(k-1)) Y
    Q.PosSemidef ∧ ConcaveAt Q Y 0 ∧
      (∃ C, Tangent Y C ∧ C ≠ 0 ∧ hessianAction Q Y C = 0) ∧
      ∃ V, Tangent Y V ∧ V ≠ 0 ∧ hessianForm Q Y V / pairing V V < 0 := by
  intro k Q
  obtain ⟨hso,_,he,⟨V,ht,hv⟩,_⟩ := critical_saddle h h3 hk hs
  have hne : V ≠ 0 := by
    intro heq
    rw [heq,hessianForm] at hv
    simp [gram,pairing_zero_right] at hv
  have hk2 : 2 ≤ k := by dsimp [k]; exact_mod_cast hk
  exact ⟨frameCost_psd (div_nonneg (by linarith : 0 ≤ k) (by linarith)) _, hso.2, he,
    V,ht,hne,div_neg_of_neg_of_pos hv ((pairing_nonneg_self V).lt_of_ne
      (Ne.symm (mt (pairing_self_eq_zero V).mp hne)))⟩

/-- The two losses in the symmetric-cost bound are separately optimal in the
order stated in the manuscript. Even this fixed family suffices. -/
theorem range_coefficients (h : CenteredTight Y) (h3 : ThirdMoment Y)
    (hk : 2 ≤ Fintype.card κ) (hs : QuadraticSpan Y) (b d : ℝ)
    (valid : ∀ (Q : Matrix ι ι ℝ) (τ : ℝ), Q.IsHermitian → 0 ≤ τ →
      ConcaveAt Q Y τ → sdp Q - b * (sdp Q + sdp (-Q)) -
        d * Fintype.card ι * τ ≤ objective Q Y) :
    1/(Fintype.card κ : ℝ) ≤ b ∧ (b = 1/(Fintype.card κ : ℝ) → 1/2 ≤ d) := by
  have test (τ : ℝ) (ht : 0 ≤ τ) :
      ∃ s : ℝ, 0 < s ∧
        1/(Fintype.card κ : ℝ) * s + (Fintype.card ι : ℝ)*τ/2 ≤
          b*s + d*Fintype.card ι*τ := by
    obtain ⟨_,hp,_,_,_,_,_⟩ := frame_curvature_at h h3 hk ht
    obtain ⟨hs',hz,hc,he⟩ := range_sharp h h3 hk hs ht
    have hu := valid _ _ hp.isHermitian ht hc
    rw [he,hz,add_zero] at hu
    refine ⟨_,hs',?_⟩
    rw [div_mul_eq_mul_div, one_mul]
    linarith
  constructor
  · obtain ⟨s,hp,hu⟩ := test 0 le_rfl
    apply le_of_mul_le_mul_right _ hp
    linarith
  · intro he
    obtain ⟨s,hp,hu⟩ := test 1 zero_le_one
    rw [he] at hu
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < Fintype.card ι by exact_mod_cast Fintype.card_pos)
    linarith

end
end SharpPSD
