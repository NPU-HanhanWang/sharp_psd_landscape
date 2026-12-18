module

public import SharpPSD.Saddle
public import SharpPSD.WeightedSimplex

/-! The unattained locality gap from §4.2. Each ratio strictly between
(k-1)/k and 1 already occurs at the fixed directed simplex factor. -/

@[expose] public section

open scoped Matrix Topology
open Matrix Filter

namespace SharpPSD
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem StrictLocalMaxModulo.isLocalMaxOn {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (h : StrictLocalMaxModulo Q Y) :
    IsLocalMaxOn (objective Q) {W : Matrix ι κ ℝ | Feasible W} Y := by
  obtain ⟨_,U,ho,hy,hm⟩ := h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hy)] with W hw hu
  by_cases hp : objective Q Y ≤ objective Q W
  · exact (hm W hu hw hp).2.le
  · exact le_of_not_ge hp

def localRatios (κ : Type) [Fintype κ] : Set ℝ :=
  {r | ∃ (ι : Type) (_ : Fintype ι) (Q : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ),
    Q.PosSemidef ∧ Q ≠ 0 ∧ Feasible Y ∧
    IsLocalMaxOn (objective Q) {W : Matrix ι κ ℝ | Feasible W} Y ∧
    objective Q Y / sdp Q = r}

def strictRankRatios (κ : Type) [Fintype κ] [DecidableEq κ] : Set ℝ :=
  {r | ∃ (ι : Type) (_ : Fintype ι) (Q : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ),
    Q.PosSemidef ∧ Q.rank = Fintype.card κ + 1 ∧ StrictLocalMaxModulo Q Y ∧
    objective Q Y / sdp Q = r}

def smallStrictRatios (κ : Type) [Fintype κ] [DecidableEq κ] : Set ℝ :=
  {r | ∃ (ι : Type) (_ : Fintype ι) (Q : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ),
    Fintype.card ι = Fintype.card κ * (Fintype.card κ + 1) ∧
    Q.PosSemidef ∧ Q.rank = Fintype.card κ + 1 ∧ StrictLocalMaxModulo Q Y ∧
    objective Q Y / sdp Q = r}

theorem strictRankRatios_subset : strictRankRatios κ ⊆ localRatios κ := by
  rintro r ⟨ι,hi,Q,Y,hQ,hr,hl,he⟩
  refine ⟨ι,hi,Q,Y,hQ,?_,hl.1,hl.isLocalMaxOn,he⟩
  intro hz
  rw [hz,Matrix.rank_zero] at hr
  omega

theorem smallStrictRatios_subset : smallStrictRatios κ ⊆ strictRankRatios κ := by
  rintro r ⟨ι,hi,Q,Y,_,hQ,hr,hl,he⟩
  exact ⟨ι,hi,Q,Y,hQ,hr,hl,he⟩

/-- Every intermediate ratio is realized on just k(k+1) rows. -/
theorem simplex_ratios (hk : 2 ≤ Fintype.card κ) :
    Set.Ioo (((Fintype.card κ : ℝ)-1)/Fintype.card κ) 1 ⊆ smallStrictRatios κ := by
  let k := (Fintype.card κ : ℝ)
  have hk' : 2 ≤ k := by unfold k; exact_mod_cast hk
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  rintro r ⟨hl,hr⟩
  have hp := (div_pos hk1 hk0).trans hl
  have ha := (one_lt_div hp).mpr hr
  have hb : 1/r < k/(k-1) := by
    rw [div_lt_div_iff₀ hp hk1, one_mul, mul_comm k]
    exact (div_lt_iff₀ hk0).mp hl
  obtain ⟨hq,hqk,hs,hv,_⟩ := simplexFrame_strict κ hk ha hb
  exact ⟨SimplexEdge κ,inferInstance,_,_,simplexEdge_card κ,hq,hqk,hs,by simpa using hv⟩

/-- The endpoint is excluded even for arbitrary PSD ranks and arbitrary row counts. -/
theorem localRatios_lower (hk : 2 ≤ Fintype.card κ) :
    localRatios κ ⊆ Set.Ioi (((Fintype.card κ : ℝ)-1)/Fintype.card κ) := by
  classical
  rintro _ ⟨ι,hi,Q,Y,hQ,hn,hY,hl,rfl⟩
  exact (lt_div_iff₀ (nonzero_cost_sdp_pos hQ hn)).mpr (strict_local_bound hQ hn hY hk hl)

private theorem locality_infimum_aux (hk : 2 ≤ Fintype.card κ)
    {S : Set ℝ} (h₁ : smallStrictRatios κ ⊆ S) (h₂ : S ⊆ localRatios κ) :
    sInf S = ((Fintype.card κ : ℝ)-1)/Fintype.card κ ∧ sInf S ∉ S := by
  let c := ((Fintype.card κ : ℝ)-1)/Fintype.card κ
  have hk' : (2:ℝ) ≤ Fintype.card κ := by exact_mod_cast hk
  have hc : c < 1 := (div_lt_one (by linarith : 0 < (Fintype.card κ : ℝ))).mpr (by linarith)
  have hl : S ⊆ Set.Ioi c := h₂.trans (localRatios_lower hk)
  have hu : Set.Ioo c 1 ⊆ S := (simplex_ratios hk).trans h₁
  have hg : IsGLB S c := by
    constructor
    · intro x hx
      exact (show c < x from hl hx).le
    · intro b hb
      by_contra! he
      obtain ⟨x,hx,hx'⟩ := exists_between (lt_min he hc)
      exact not_lt_of_ge (hb (hu ⟨hx,hx'.trans_le (min_le_right _ _)⟩))
        (hx'.trans_le (min_le_left _ _))
  obtain ⟨x,hx,hx'⟩ := exists_between hc
  have he := hg.csInf_eq ⟨x,hu ⟨hx,hx'⟩⟩
  exact ⟨he, fun hs => he.not_gt (hl hs)⟩

/-- Local maxima of arbitrary nonzero PSD costs. -/
theorem local_infimum (hk : 2 ≤ Fintype.card κ) :
    sInf (localRatios κ) = ((Fintype.card κ : ℝ)-1)/Fintype.card κ ∧
      sInf (localRatios κ) ∉ localRatios κ :=
  locality_infimum_aux hk (smallStrictRatios_subset.trans strictRankRatios_subset) (Set.Subset.refl _)

/-- Strict local maxima modulo rotations at the first rank above the threshold. -/
theorem strict_rank_infimum (hk : 2 ≤ Fintype.card κ) :
    sInf (strictRankRatios κ) = ((Fintype.card κ : ℝ)-1)/Fintype.card κ ∧
      sInf (strictRankRatios κ) ∉ strictRankRatios κ :=
  locality_infimum_aux hk smallStrictRatios_subset strictRankRatios_subset

/-- The same infimum at the fixed row count n = k(k+1). -/
theorem small_strict_infimum (hk : 2 ≤ Fintype.card κ) :
    sInf (smallStrictRatios κ) = ((Fintype.card κ : ℝ)-1)/Fintype.card κ ∧
      sInf (smallStrictRatios κ) ∉ smallStrictRatios κ :=
  locality_infimum_aux hk (Set.Subset.refl _)
    (smallStrictRatios_subset.trans strictRankRatios_subset)

end
end SharpPSD

