module

public import SharpPSD.Certificate

@[expose] public section
open scoped BigOperators Matrix Topology
open Finset Matrix Filter

namespace SharpPSD
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]


/-- Gram matrix of the centered orthogonal projections, divided by c. -/
def normalizedGram (Y : Matrix ι κ ℝ) :=
  (((Fintype.card κ : ℝ)-1)/Fintype.card κ)⁻¹ • gram (centerRows Y)

omit [DecidableEq ι] [Fintype ι] in
theorem centerRows_trace {Y : Matrix ι κ ℝ} (hY : Feasible Y)
    (hk : 2 ≤ Fintype.card κ) (i : ι) : ∑ j, centerRows Y i (j,j) = 0 := by
  have hp : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (by omega : 0 < Fintype.card κ)
  have hu : ∑ j, Y i j * Y i j = 1 := hY i
  simp [centerRows,projectorEntry,sum_sub_distrib,hu,hp.ne']

omit [DecidableEq ι] [Fintype ι] in
theorem normalizedGram_feasible {Y : Matrix ι κ ℝ} (hY : Feasible Y)
    (hk : 2 ≤ Fintype.card κ) : normalizedGram Y ∈ elliptope := by
  have hk' : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hk
  have hp : (0:ℝ) < Fintype.card κ := by linarith
  have hq : (0:ℝ) < Fintype.card κ - 1 := by linarith
  refine ⟨(gram_psd (centerRows Y)).smul (inv_nonneg.mpr (div_pos hq hp).le), ?_⟩
  intro i
  rw [normalizedGram, Matrix.smul_apply, smul_eq_mul, centerRows_gram hY hk, hY i]
  field_simp

omit [DecidableEq ι] [Fintype ι] in
theorem projector_trace_identity {Y : Matrix ι κ ℝ} (hY : Feasible Y)
    (hk : 2 ≤ Fintype.card κ) (i j : ι) :
    (∑ a, ∑ b, projectorEntry 1 (Y i) a b * projectorEntry 1 (Y j) a b) /
      ((Fintype.card κ : ℝ)-1) =
        ((Fintype.card κ : ℝ)-1) / Fintype.card κ + normalizedGram Y i j / Fintype.card κ := by
  have hk' : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hk
  have hp : (0:ℝ) < Fintype.card κ := by linarith
  have hq : (0:ℝ) < Fintype.card κ - 1 := by linarith
  rw [projector_pair _ _ _ _ (hY i) (hY j), normalizedGram, Matrix.smul_apply,
    smul_eq_mul, centerRows_gram hY hk, gram_apply]
  field_simp
  ring

/-- Equation (certificate). Each step of the semidefinite order is a PSD difference. -/
theorem matrix_certificate {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ} {τ : ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    (hc : ConcaveAt Q Y τ) :
    let k := (Fintype.card κ : ℝ)
    let D := diagonal (multiplier Q Y)
    let S := (1/k) • (Q ⊙ normalizedGram Y)
    (D + (τ/2) • (1 : Matrix ι ι ℝ) - (((k-1)/k) • Q + S)).PosSemidef ∧ S.PosSemidef := by
  intro k D S
  have hk' : 2 ≤ k := by dsimp [k]; exact_mod_cast hk
  have hp : 0 < k := by linarith
  have hq : 0 < k - 1 := by linarith
  have hS : S.PosSemidef := (hQ.hadamard (normalizedGram_feasible hY hk).1).smul (by positivity)
  have hD : D.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (by ext; simp)
  have hσ (t : ℝ) {A : Matrix ι ι ℝ} (ha : A.IsHermitian) : (t • A).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, ha.eq]
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg ((hD.add (hσ _ Matrix.isHermitian_one)).sub
    ((hσ _ hQ.isHermitian).add hS.isHermitian)) ?_, hS⟩
  intro x
  let X := vecMulVec x x
  have hx : X.PosSemidef := by simpa using Matrix.posSemidef_vecMulVec_self_star x
  have ht := certificate_test hx hY hk hc
  have he : pairing S X = pairing Q (X ⊙ gram (centerRows Y)) / (k-1) := by
    simp only [S, normalizedGram, pairing, Matrix.smul_apply, smul_eq_mul, hadamard_apply, sum_div]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    change 1/k * (Q i j * (((k-1)/k)⁻¹ * _)) * _ = _
    field_simp
  have hI : pairing 1 X = ∑ i, X i i := by rw [← diagonal_one, pairing_diagonal]; simp
  change 0 ≤ quadratic _ x
  rw [← binaryValue_eq_quadratic, binaryValue, pairing_sub_left, pairing_add_left, pairing_add_left,
    pairing_scale, pairing_scale, he, hI]
  have hh := (div_le_iff₀ hq).mpr (show pairing Q (X ⊙ gram (centerRows Y)) ≤
      (pairing D X + τ/2 * (∑ i, X i i) - (k-1)/k * pairing Q X) * (k-1) from
    (mul_comm (k-1) _).symm ▸ ht)
  linarith

/-- A certified additive error, then truncation of the upper estimate at zero. -/
theorem noisy_certificate {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ} {τ t η : ℝ}
    (hQ : Q.PosSemidef) (hY : Feasible Y) (hk : 2 ≤ Fintype.card κ)
    (hc : ConcaveAt Q Y τ) (he : |τ-t| ≤ η) :
    opt Q ≤ sdp Q ∧ sdp Q ≤ (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1) *
      (objective Q Y + (Fintype.card ι : ℝ) * max 0 (t+η) / 2) :=
  upper_certificate hQ hY hk (concaveAt_mono hc
    ((show τ ≤ t+η by linarith [(abs_le.mp he).2]).trans (le_max_right _ _)))

/-- Applies in particular when σ is the least eigenvalue. -/
theorem scalar_shift_bound {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ} {τ σ : ℝ}
    (hQ : (Q - σ • (1 : Matrix ι ι ℝ)).PosSemidef) (hY : Feasible Y)
    (hk : 2 ≤ Fintype.card κ) (hc : ConcaveAt Q Y τ) :
    ((Fintype.card κ : ℝ) - 1) / Fintype.card κ * sdp Q +
      (Fintype.card ι : ℝ) * σ / Fintype.card κ - (Fintype.card ι : ℝ) * τ / 2 ≤ objective Q Y := by
  have he : diagonal (fun _ : ι => σ) = σ • (1 : Matrix ι ι ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    shifted_curvature_bound (fun _ => σ) (he.symm ▸ hQ) hY hk hc

end
end SharpPSD
