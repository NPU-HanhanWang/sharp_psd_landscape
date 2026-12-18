module

public import SharpPSD.Nonattainment

@[expose] public section
open scoped BigOperators Matrix Topology
open Finset Matrix Filter

namespace SharpPSD
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]


/-- An optimum with a spare column gives an attained dual by a tangent test. -/
theorem upper_dual {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ d : ι → ℝ, (diagonal d - A).PosSemidef ∧ ∑ i, d i = sdp A := by
  obtain ⟨X,hX,hv,_⟩ := sdp_attained A
  obtain ⟨U,rfl⟩ := psd_has_gram hX.1
  let Y : Matrix ι (Option ι) ℝ := of fun i j => j.elim 0 (U i)
  have he : gram Y = gram U := by
    ext i j
    simp [gram_apply, Y, Fintype.sum_option]
  have hy : Feasible Y := by intro i; rw [he]; exact hX.2 _
  have hval : objective A Y = sdp A := by rw [objective, he, hv]
  have hm : IsLocalMaxOn (objective A) {W : Matrix ι (Option ι) ℝ | Feasible W} Y := by
    apply IsMaxOn.isLocalMaxOn
    intro W hW
    rw [hval]
    exact pairing_le_sdp A (gram_mem_elliptope hW)
  have hc := (local_maximum_secondOrder hA hy hm).2
  refine ⟨multiplier A Y, ?_, (sum_multiplier _ _).trans hval⟩
  apply PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_diagonal_of_self_adjoint _ (by ext; simp)).sub hA)
  intro x
  let z : Option ι → ℝ := Pi.single none 1
  have ht : Tangent Y (vecMulVec x z) := by
    intro i
    simp [Y, vecMulVec_apply, z, Fintype.sum_option]
  have h := hc _ ht
  rw [hessianForm, pairing_outer_gram, zero_mul, show ∑ a, z a * z a = 1 by
    simp [z, Fintype.sum_option], mul_one] at h
  change 0 ≤ quadratic (slack A Y) x
  linarith

theorem lower_dual {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ b : ι → ℝ, (A - diagonal b).PosSemidef ∧ ∑ i, b i = -sdp (-A) := by
  obtain ⟨d,hp,hs⟩ := upper_dual hA.neg
  refine ⟨-d, ?_, by simp [sum_neg_distrib, hs]⟩
  rw [show diagonal (-d) = -diagonal d by ext; simp [diagonal_apply]; split <;> simp]
  simpa only [sub_neg_eq_add, add_comm] using hp

theorem symmetric_range {A : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hA : A.IsHermitian) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    {τ : ℝ} (hc : ConcaveAt A Y τ) :
    sdp A - (sdp A + sdp (-A)) / Fintype.card κ -
      (Fintype.card ι : ℝ)*τ/2 ≤ objective A Y := by
  obtain ⟨b,hp,hs⟩ := lower_dual hA
  have h := shifted_curvature_bound b hp hY hk hc
  rw [hs] at h
  have hp' : (0:ℝ) < Fintype.card κ := by exact_mod_cast (by omega : 0 < Fintype.card κ)
  refine le_trans (le_of_eq ?_) h
  field_simp; ring

theorem symmetric_strict {A : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hA : A.IsHermitian) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    (hr : 0 < sdp A + sdp (-A))
    (hm : IsLocalMaxOn (objective A) {W : Matrix ι κ ℝ | Feasible W} Y) :
    sdp A - (sdp A + sdp (-A)) / Fintype.card κ < objective A Y := by
  obtain ⟨b,hp,hs⟩ := lower_dual hA
  have hn : A - diagonal b ≠ 0 := by
    intro he
    have h : sdp (A - diagonal b) = 0 := by
      obtain ⟨X,_,hv,_⟩ := sdp_attained (A-diagonal b)
      rw [← hv,he]; simp [pairing]
    rw [sdp_sub_diagonal, hs] at h
    linarith
  have hm' : IsLocalMaxOn (objective (A - diagonal b)) {W : Matrix ι κ ℝ | Feasible W} Y := by
    filter_upwards [hm, self_mem_nhdsWithin] with W hw hf
    rw [objective_sub_diagonal b hY, objective_sub_diagonal b (show Feasible W from hf)]
    exact sub_le_sub hw le_rfl
  have h := strict_local_bound hp hn hY hk hm'
  rw [objective_sub_diagonal b hY, sdp_sub_diagonal, hs] at h
  have hp' : (0:ℝ) < Fintype.card κ := by exact_mod_cast (by omega : 0 < Fintype.card κ)
  field_simp at h ⊢
  linarith

end
end SharpPSD
