module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic

/-! The real elliptope, the product of unit spheres, and the tangent quadratic form.
The latter is the form used in equation (derivatives) of the manuscript. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The Frobenius pairing of two real matrices. -/
def pairing {μ : Type*} [Fintype μ] (A B : Matrix ι μ ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

def gram (Y : Matrix ι κ ℝ) : Matrix ι ι ℝ := Y * Yᵀ

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem gram_apply (Y : Matrix ι κ ℝ) (i j : ι) :
    gram Y i j = ∑ a, Y i a * Y j a := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem gram_psd (Y : Matrix ι κ ℝ) : (gram Y).PosSemidef := by
  simpa only [gram, conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose Y

/-- Feasible factors, with their unit-row conditions expressed through the Gram matrix. -/
def Feasible (Y : Matrix ι κ ℝ) : Prop := ∀ i, gram Y i i = 1

def Tangent (Y V : Matrix ι κ ℝ) : Prop := ∀ i, ∑ a, Y i a * V i a = 0

def elliptope : Set (Matrix ι ι ℝ) := {X | X.PosSemidef ∧ ∀ i, X i i = 1}

omit [Fintype ι] [DecidableEq ι] in
theorem gram_mem_elliptope {Y : Matrix ι κ ℝ} (hY : Feasible Y) :
    gram Y ∈ elliptope := ⟨gram_psd Y, hY⟩

def objective (Q : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) : ℝ := pairing Q (gram Y)

def sdp (Q : Matrix ι ι ℝ) : ℝ := sSup (pairing Q '' elliptope)

def signVectors : Set (ι → ℝ) := {x | ∀ i, x i = -1 ∨ x i = 1}

def binaryValue (Q : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := pairing Q (vecMulVec x x)

def opt (Q : Matrix ι ι ℝ) : ℝ := sSup (binaryValue Q '' signVectors)

def multiplier (Q : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) (i : ι) : ℝ :=
  ∑ j, Q i j * gram Y i j

def slack (Q : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  diagonal (multiplier Q Y) - Q

/-- The first-order stationarity equation (derivatives). -/
def Stationary (Q : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) : Prop := slack Q Y * Y = 0

/-- The Hessian quadratic form in the Frobenius metric from (derivatives). -/
def hessianForm (Q : Matrix ι ι ℝ) (Y V : Matrix ι κ ℝ) : ℝ :=
  -2 * pairing (slack Q Y) (gram V)

def ConcaveAt (Q : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) (τ : ℝ) : Prop :=
  ∀ V, Tangent Y V → hessianForm Q Y V ≤ τ * pairing V V

def SecondOrder (Q : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) : Prop :=
  Stationary Q Y ∧ ConcaveAt Q Y 0

omit [DecidableEq ι] in
theorem pairing_nonneg {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ pairing A B := by
  have h := (hA.hadamard hB).dotProduct_mulVec_nonneg (fun _ => 1)
  simpa [pairing, dotProduct, Matrix.mulVec, Matrix.hadamard] using h

omit [DecidableEq ι] in
theorem pairing_sub_left (A B X : Matrix ι κ ℝ) :
    pairing (A - B) X = pairing A X - pairing B X := by
  simp [pairing, sub_mul, sum_sub_distrib]

omit [DecidableEq ι] in
theorem pairing_sub_right (A B X : Matrix ι κ ℝ) :
    pairing A (B - X) = pairing A B - pairing A X := by
  simp [pairing, mul_sub, sum_sub_distrib]

theorem pairing_diagonal (d : ι → ℝ) (X : Matrix ι ι ℝ) :
    pairing (diagonal d) X = ∑ i, d i * X i i := by
  classical
  simp [pairing, Matrix.diagonal_apply, ite_mul]

omit [DecidableEq ι] in
theorem normSq_eq_sum_gram_diag (V : Matrix ι κ ℝ) :
    pairing V V = ∑ i, gram V i i := rfl

omit [DecidableEq ι] in
theorem sum_multiplier (Q : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) :
    ∑ i, multiplier Q Y i = objective Q Y := rfl

open scoped MatrixOrder in
theorem psd_has_gram {X : Matrix ι ι ℝ} (hX : X.PosSemidef) :
    ∃ U : Matrix ι ι ℝ, X = gram U := by
  obtain ⟨S, heq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  exact ⟨Sᵀ, by simpa only [gram, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, transpose_transpose] using heq⟩

omit [Fintype ι] [DecidableEq ι] in
theorem binary_mem_elliptope {x : ι → ℝ} (hx : x ∈ signVectors) :
    vecMulVec x x ∈ elliptope := by
  change ∀ i, x i = -1 ∨ x i = 1 at hx
  refine ⟨?_, ?_⟩
  · simpa using Matrix.posSemidef_vecMulVec_self_star x
  · intro i
    change x i * x i = 1
    rcases hx i with hi | hi <;> norm_num [hi]

omit [Fintype ι] [DecidableEq ι] in
theorem elliptope_nonempty : (elliptope (ι := ι)).Nonempty := by
  exact ⟨_, binary_mem_elliptope (x := fun _ => 1) (fun _ => Or.inr rfl)⟩

theorem elliptope_isCompact : IsCompact (elliptope (ι := ι)) := by
  have hclosed : IsClosed (elliptope (ι := ι)) := by
    rw [show elliptope (ι := ι) =
      {X | X.PosSemidef} ∩ ⋂ i : ι, {X : Matrix ι ι ℝ | X i i = 1} by
        ext X
        simp [elliptope]]
    exact isClosed_setOfPred_posSemidef.inter (isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const)
  let box : Set (Matrix ι ι ℝ) := Set.pi Set.univ fun _ =>
    Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset hclosed ?_
  intro X hX
  obtain ⟨U, rfl⟩ := psd_has_gram hX.1
  intro i _ j _
  simp only [Set.mem_Icc, gram_apply]
  have hp := sum_nonneg (s := univ) (f := fun a => (U i a + U j a)^2)
    (fun a _ => sq_nonneg _)
  have hm := sum_nonneg (s := univ) (f := fun a => (U i a - U j a)^2)
    (fun a _ => sq_nonneg _)
  simp_rw [add_sq, sum_add_distrib, mul_assoc, ← mul_sum, pow_two] at hp
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum, pow_two] at hm
  have hii := (gram_apply U i i).symm ▸ hX.2 i
  have hjj := (gram_apply U j j).symm ▸ hX.2 j
  constructor <;> linarith

theorem sdp_attained (Q : Matrix ι ι ℝ) :
    ∃ X ∈ elliptope, pairing Q X = sdp Q ∧ ∀ Z ∈ elliptope, pairing Q Z ≤ sdp Q := by
  have hc : Continuous (pairing Q) := by unfold pairing; fun_prop
  obtain ⟨X, hX, hmax⟩ := elliptope_isCompact.exists_isMaxOn elliptope_nonempty hc.continuousOn
  have hg : IsGreatest (pairing Q '' elliptope) (pairing Q X) := by
    refine ⟨⟨X, hX, rfl⟩, ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩
    exact hmax hZ
  have heq : sdp Q = pairing Q X := hg.csSup_eq
  exact ⟨X, hX, heq.symm, fun Z hZ => heq ▸ hmax hZ⟩

theorem pairing_le_sdp (Q : Matrix ι ι ℝ) {X : Matrix ι ι ℝ} (hX : X ∈ elliptope) :
    pairing Q X ≤ sdp Q := by
  obtain ⟨Z, hZ, hval, hmax⟩ := sdp_attained Q
  exact hmax X hX

theorem opt_le_sdp (Q : Matrix ι ι ℝ) : opt Q ≤ sdp Q := by
  apply csSup_le
  · exact ⟨_, ⟨fun _ => 1, fun _ => Or.inr rfl, rfl⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact pairing_le_sdp Q (binary_mem_elliptope hx)

omit [DecidableEq ι] in
theorem opt_attained (Q : Matrix ι ι ℝ) :
    ∃ x ∈ signVectors, binaryValue Q x = opt Q := by
  classical
  let values := binaryValue Q '' signVectors
  have hf : values.Finite := by
    let encode (f : ι → Bool) := binaryValue Q (fun i => if f i then 1 else -1)
    refine (Set.finite_range encode).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun i => decide (x i = 1), congrArg (binaryValue Q) ?_⟩
    funext i
    rcases hx i with hi | hi <;> norm_num [hi]
  have hn : hf.toFinset.Nonempty :=
    ⟨_, hf.mem_toFinset.mpr ⟨fun _ => 1, fun _ => Or.inr rfl, rfl⟩⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image hf.toFinset id hn
  obtain ⟨x, hx, rfl⟩ := hf.mem_toFinset.mp ht
  have hg : IsGreatest values (binaryValue Q x) :=
    ⟨⟨x, hx, rfl⟩, fun s hs => hmax s (hf.mem_toFinset.mpr hs)⟩
  exact ⟨x, hx, hg.csSup_eq.symm⟩

theorem sdp_eq_of_upper {Q X : Matrix ι ι ℝ} (hX : X ∈ elliptope)
    (hupper : ∀ Z ∈ elliptope, pairing Q Z ≤ pairing Q X) :
    sdp Q = pairing Q X := by
  obtain ⟨Z, hZ, hval, _⟩ := sdp_attained Q
  exact le_antisymm (hval ▸ hupper Z hZ) (pairing_le_sdp Q hX)

theorem slack_certificate {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hY : Feasible Y) (h : (slack Q Y).PosSemidef) : objective Q Y = sdp Q := by
  symm
  apply sdp_eq_of_upper (gram_mem_elliptope hY)
  intro X hX
  have hnonneg := pairing_nonneg h hX.1
  simp only [slack, pairing_sub_left, pairing_diagonal, hX.2, mul_one, sum_multiplier] at hnonneg
  exact sub_nonneg.mp hnonneg

end
end SharpPSD
