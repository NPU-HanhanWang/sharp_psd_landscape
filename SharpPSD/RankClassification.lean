module

public import SharpPSD.RankGap
public import SharpPSD.Weighted

/-! Classification at the first cost rank above the threshold.
The signs and the common optimizer are found before restricting to the nonzero rows.
All weighted moment computations first run on the original index set with zero
weights. Restriction is performed only when packaging the conclusion. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Retained indices, equivalently the nonzero rows of a PSD cost. -/
abbrev Active (Q : Matrix ι ι ℝ) := {i : ι // Q i i ≠ 0}

def signedFactor (Q : Matrix ι ι ℝ) (s : ι → ℝ) (Y : Matrix ι κ ℝ) :
    Matrix (Active Q) κ ℝ := of fun i a => s i * Y i a

def signedCost (Q : Matrix ι ι ℝ) (s : ι → ℝ) : Matrix (Active Q) (Active Q) ℝ :=
  of fun i j => s i * Q i j * s j

/-- A nonzero PSD cost has strictly positive SDP value. -/
theorem nonzero_cost_sdp_pos {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hne : Q ≠ 0) :
    0 < sdp Q := by
  have hm : (1 : Matrix ι ι ℝ) ∈ elliptope := ⟨Matrix.PosSemidef.one, by simp⟩
  apply lt_of_lt_of_le _ (pairing_le_sdp Q hm)
  have hn := pairing_nonneg hQ hm.1
  refine hn.lt_of_ne ?_
  intro he
  have hv : pairing Q (gram (1 : Matrix ι ι ℝ)) = 0 := by simpa [gram] using he.symm
  exact hne (by simpa using psd_kill_gram hQ hv)

variable {Q : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ} {s : ι → ℝ}

structure EqualityData (Q : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) (s : ι → ℝ) : Prop where
  psd : Q.PosSemidef
  unit : Feasible Y
  width : 2 ≤ Fintype.card κ
  rank : Q.rank = Fintype.card κ + 1
  second : SecondOrder Q Y
  equality : objective Q Y = ((Fintype.card κ : ℝ) - 1) / Fintype.card κ * sdp Q
  signs : s ∈ signVectors
  optimal : binaryValue Q s = sdp Q

private theorem equality_signs (hQ : Q.PosSemidef) (hY : Feasible Y)
    (hk : 2 ≤ Fintype.card κ) (hr : Q.rank = Fintype.card κ + 1) (hso : SecondOrder Q Y)
    (he : objective Q Y = ((Fintype.card κ : ℝ) - 1) / Fintype.card κ * sdp Q) :
    ∃ s, EqualityData Q Y s := by
  obtain ⟨s,hs,hv⟩ := opt_attained Q
  refine ⟨s,hQ,hY,hk,hr,hso,he,hs,hv.trans (le_antisymm (opt_le_sdp Q) ?_)⟩
  have hb := cost_rank_binary_gap hQ hY hk hr hso
  have hk' : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (by omega : 0 < Fintype.card κ)
  rw [he] at hb
  field_simp at hb
  linarith

namespace EqualityData

variable (E : EqualityData Q Y s)
include E

omit [DecidableEq κ] in
private theorem hk : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast E.width

omit [DecidableEq κ] in
private theorem pos : 0 < sdp Q := by
  apply nonzero_cost_sdp_pos E.psd
  intro h
  have h' := E.rank
  rw [h, Matrix.rank_zero] at h'
  omega

omit [DecidableEq κ] in
private theorem mass : 0 < ∑ i, multiplier Q Y i := by
  rw [sum_multiplier, E.equality]
  have := E.hk
  exact mul_pos (div_pos (by linarith) (by linarith)) E.pos

private theorem inj : Function.Injective (Q * Y).mulVec := by
  apply injective_of_nonglobal E.psd E.unit E.width E.second
  rw [E.equality]
  have := E.hk
  exact mul_lt_of_lt_one_left E.pos ((div_lt_one (by linarith : (0 : ℝ) < Fintype.card κ)).2
    (by linarith))

omit [DecidableEq κ] in
private theorem sq (i : ι) : s i * s i = 1 := by
  rcases E.signs i with h | h <;> norm_num [h]

omit [DecidableEq κ] in
private theorem sign_ne : Q *ᵥ s ≠ 0 := by
  intro hn
  have hv := E.optimal
  rw [binaryValue_eq_quadratic, quadratic, hn, dotProduct_zero] at hv
  exact E.pos.ne hv

omit [DecidableEq κ] in
private theorem stat : Q * Y = diagonal (multiplier Q Y) * Y := by
  have hs := E.second.1
  rw [Stationary, slack, Matrix.sub_mul] at hs
  exact (sub_eq_zero.mp hs).symm

omit [DecidableEq κ] in
private theorem tstat : Yᵀ * Q = Yᵀ * diagonal (multiplier Q Y) := by
  have hs : Qᵀ = Q := by simpa using E.psd.isHermitian.eq
  simpa [transpose_mul, hs] using congrArg Matrix.transpose E.stat

private theorem sign_eq :
    diagonal (multiplier Q Y) *ᵥ s =
      ((Fintype.card κ - 1 : ℝ) / Fintype.card κ) • (Q *ᵥ s) := by
  have hp := certificate_psd E.psd E.unit E.width E.second.2
  have hs := (binary_mem_elliptope E.signs).2
  have hv : binaryValue (diagonal (multiplier Q Y) -
      (((Fintype.card κ : ℝ)-1) / Fintype.card κ) • Q) s = 0 := by
    rw [binaryValue, pairing_sub_left, pairing_scale, pairing_diagonal]
    simp only [hs,mul_one,sum_multiplier,E.equality]
    rw [← E.optimal, binaryValue, sub_self]
  rw [binaryValue_eq_quadratic, quadratic] at hv
  have hh := (hp.dotProduct_mulVec_zero_iff (x := s)).mp (by simpa using hv)
  rw [sub_mulVec,smul_mulVec] at hh
  exact sub_eq_zero.mp hh

private theorem sign_eigen (i : ι) :
    (Q *ᵥ s) i = (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1) * multiplier Q Y i * s i := by
  have h := congrFun E.sign_eq i
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at h
  have := E.hk
  have hk0 : (0 : ℝ) < Fintype.card κ := by linarith
  have hk1 : (0 : ℝ) < Fintype.card κ - 1 := by linarith
  field_simp at h ⊢
  linarith

omit [DecidableEq κ] in
private theorem eigen_orth {x : ι → ℝ}
    (hx : diagonal (multiplier Q Y) *ᵥ x =
      (((Fintype.card κ : ℝ)-1) / Fintype.card κ) • (Q *ᵥ x)) :
    Yᵀ *ᵥ (Q *ᵥ x) = 0 := by
  have he : Yᵀ *ᵥ (Q *ᵥ x) =
      (((Fintype.card κ : ℝ)-1) / Fintype.card κ) • (Yᵀ *ᵥ (Q *ᵥ x)) := by
    conv_lhs => rw [mulVec_mulVec, E.tstat, ← mulVec_mulVec, hx, mulVec_smul]
  funext i
  have h := congrFun he i
  rw [Pi.smul_apply, smul_eq_mul] at h
  have := E.hk
  have hk0 : (0 : ℝ) < Fintype.card κ := by linarith
  field_simp at h
  simp only [Pi.zero_apply]
  linarith

private theorem orth : Yᵀ *ᵥ (Q *ᵥ s) = 0 := E.eigen_orth E.sign_eq

private theorem centered (a : κ) : ∑ i, multiplier Q Y i * s i * Y i a = 0 := by
  have hz : Yᵀ *ᵥ (diagonal (multiplier Q Y) *ᵥ s) = 0 := by
    rw [E.sign_eq, mulVec_smul, E.orth, smul_zero]
  have hh := congrFun hz a
  change ∑ i, Y i a * (diagonal (multiplier Q Y) *ᵥ s) i = 0 at hh
  simpa only [mulVec_diagonal,
    mul_comm (Y _ a)] using hh

private theorem kill : Q * (diagonal s * centerRows Y) = 0 := by
  have hgram : gram (diagonal s * centerRows Y) = vecMulVec s s ⊙ gram (centerRows Y) := by
    ext i j
    simp only [gram_apply, diagonal_mul, hadamard_apply, vecMulVec_apply, mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  apply psd_kill_gram E.psd
  rw [hgram]
  apply certificate_sign E.psd E.unit E.width E.second.2 E.signs
  rw [E.optimal,E.equality]

private theorem secondMoment (a b : κ) :
    ∑ i, multiplier Q Y i * Y i a * Y i b =
      ((∑ i, multiplier Q Y i) / Fintype.card κ) * (if a = b then 1 else 0) := by
  let x := (diagonal s * centerRows Y).col (a,b)
  have hx : Q *ᵥ x = 0 := by
    funext i
    exact congrFun (congrFun E.kill i) (a,b)
  have he : (diagonal (multiplier Q Y) *ᵥ s) ⬝ᵥ x = 0 := by
    have h : x ⬝ᵥ (Q *ᵥ s) = 0 := by simpa [hx] using E.psd.isHermitian.star_dotProduct_mulVec_comm x s
    rw [E.sign_eq, smul_dotProduct, dotProduct_comm, h, smul_zero]
  have hterm (i : ι) : (diagonal (multiplier Q Y) *ᵥ s) i * x i =
      multiplier Q Y i / Fintype.card κ * (if a = b then 1 else 0) -
        multiplier Q Y i * Y i a * Y i b := by
    simp only [mulVec_diagonal,x,Matrix.col,transpose_apply,diagonal_mul,centerRows,of_apply,projectorEntry]
    rw [show ∀ u v t : ℝ, u * v * (v * t) = v * v * (u * t) from by intros; ring, E.sq]
    split <;> ring
  rw [dotProduct] at he
  simp only [hterm, sum_sub_distrib, ← sum_mul, ← sum_div] at he
  exact (sub_eq_zero.mp he).symm

private theorem thirdMoment (a b c : κ) :
    ∑ i, multiplier Q Y i * s i * Y i a * Y i b * Y i c = 0 := by
  have h : Yᵀ * diagonal (multiplier Q Y) * (diagonal s * centerRows Y) = 0 := by
    rw [← E.tstat, Matrix.mul_assoc, E.kill, Matrix.mul_zero]
  have he := congrFun (congrFun h a) (b,c)
  rw [Matrix.mul_apply, Matrix.zero_apply] at he
  have hterm (i : ι) :
      (Yᵀ * diagonal (multiplier Q Y)) a i * (diagonal s * centerRows Y) i (b,c) =
        multiplier Q Y i * s i * Y i a * (if b = c then 1/(Fintype.card κ : ℝ) else 0) -
        multiplier Q Y i * s i * Y i a * Y i b * Y i c := by
    simp only [mul_diagonal, transpose_apply,diagonal_mul,centerRows,of_apply,projectorEntry]
    ring
  simp only [hterm, sum_sub_distrib, ← sum_mul, E.centered, zero_mul, zero_sub, neg_eq_zero] at he
  exact he

private theorem weight_pos (i : Active Q) : 0 < multiplier Q Y i :=
  (lt_of_le_of_ne E.psd.diag_nonneg (Ne.symm i.property)).trans_le
    (multiplier_ge_diag E.unit E.width E.second.2 i)

omit [DecidableEq κ] in
private theorem sum_active (f : ι → ℝ) (hf : ∀ i, multiplier Q Y i = 0 → f i = 0) :
    ∑ i : Active Q, f i = ∑ i, f i := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun i => Q i i ≠ 0) f
  have hz : ∑ i : {i // ¬ (Q i i ≠ 0)}, f i = 0 := by
    apply sum_eq_zero
    intro i _
    apply hf
    simp [multiplier, zero_cost_row E.psd i (not_not.mp i.property)]
  rw [hz, add_zero] at h
  exact h

private theorem moments :
    WeightedMoments (fun i : Active Q => multiplier Q Y i) (signedFactor Q s Y) := by
  refine ⟨E.weight_pos, ?_, ?_, ?_, ?_⟩
  · intro i
    change ∑ a, s i * Y i a * (s i * Y i a) = 1
    rw [← E.unit i, gram_apply]
    apply sum_congr rfl
    intro a _
    rw [mul_mul_mul_comm, E.sq, one_mul]
  · intro a
    simp only [signedFactor, of_apply, ← mul_assoc]
    rw [E.sum_active (fun i => multiplier Q Y i * s i * Y i a) (by intros; simp [*])]
    exact E.centered a
  · ext a b
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      E.sum_active (multiplier Q Y) (by intros; assumption), ← E.secondMoment a b,
      ← E.sum_active (fun i => multiplier Q Y i * Y i a * Y i b) (by intros; simp [*])]
    apply sum_congr rfl
    intro i _
    simp only [mul_diagonal,transpose_apply,signedFactor,of_apply]
    rw [show ∀ u v w t : ℝ, u * v * w * (u * t) = u * u * (w * v * t) from by intros; ring,
      E.sq, one_mul]
  · intro a b c
    refine Eq.trans ?_ (E.thirdMoment a b c)
    rw [← E.sum_active (fun i => multiplier Q Y i * s i * Y i a * Y i b * Y i c)
        (by intros; simp [*])]
    apply sum_congr rfl
    intro i _
    simp only [signedFactor,of_apply]
    rw [show ∀ u v w t : ℝ, u * (v * w) * (v * t) = v * v * (u * w * t)
      from by intros; ring, E.sq, one_mul]
    ring

private theorem tight : Yᵀ * (Q * Y) =
    ((∑ i, multiplier Q Y i) / Fintype.card κ) • (1 : Matrix κ κ ℝ) := by
  rw [E.stat, ← Matrix.mul_assoc]
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ← E.secondMoment a b]
  simp only [mul_diagonal, transpose_apply,mul_comm (Y _ a)]

private theorem coeff (j : ι) (z : κ → ℝ) (t : ℝ)
    (hz : Q *ᵥ (Pi.single j 1 - Y *ᵥ z) = t • (Q *ᵥ s)) (a : κ) :
    ((∑ i, multiplier Q Y i) / Fintype.card κ) * z a = multiplier Q Y j * Y j a := by
  have h := congrArg (fun u => Yᵀ *ᵥ u) hz
  rw [mulVec_smul, E.orth, smul_zero, mulVec_sub, mulVec_sub, mulVec_mulVec, E.tstat,
    mulVec_single_one, mulVec_mulVec z Q Y, mulVec_mulVec, E.tight,
    smul_mulVec, one_mulVec] at h
  have hh := congrFun (sub_eq_zero.mp h) a
  simpa only [Matrix.col,transpose_apply, mul_diagonal,Pi.smul_apply,smul_eq_mul,
    mul_comm (Y j a)] using hh.symm

private theorem tcoeff (j : ι) (z : κ → ℝ) (t : ℝ)
    (hz : Q *ᵥ (Pi.single j 1 - Y *ᵥ z) = t • (Q *ᵥ s)) :
    (∑ i, multiplier Q Y i) * t = multiplier Q Y j * s j := by
  have h : (Pi.single j 1 - Y *ᵥ z) ⬝ᵥ (Q *ᵥ s) = s ⬝ᵥ (t • (Q *ᵥ s)) := by
    rw [← hz]
    simpa only [star_trivial] using E.psd.isHermitian.star_dotProduct_mulVec_comm (Pi.single j 1 - Y *ᵥ z) s
  have hy : (Y *ᵥ z) ⬝ᵥ (Q *ᵥ s) = 0 := by
    rw [← vecMul_transpose, ← dotProduct_mulVec, E.orth, dotProduct_zero]
  rw [sub_dotProduct, hy, sub_zero, single_dotProduct, one_mul,
    dotProduct_smul, smul_eq_mul] at h
  have hs : s ⬝ᵥ (Q *ᵥ s) = sdp Q := by rw [← E.optimal,binaryValue_eq_quadratic,quadratic]
  have hh := congrFun E.sign_eq j
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, h, hs] at hh
  rw [sum_multiplier, E.equality, hh]
  ring

private theorem original_cost (i j : ι) :
    (∑ l, multiplier Q Y l) * Q i j =
      ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) *
        multiplier Q Y i * s i * multiplier Q Y j * s j +
      (Fintype.card κ : ℝ) * multiplier Q Y i * gram Y i j * multiplier Q Y j := by
  obtain ⟨z,t,hz⟩ := rank_one_complement E.psd E.inj E.rank E.sign_ne E.orth (Pi.single j 1)
  let T := ∑ l, multiplier Q Y l
  have hk0 : (0 : ℝ) < Fintype.card κ := by linarith [E.hk]
  have hdot : T * (Y *ᵥ z) i = Fintype.card κ * gram Y i j * multiplier Q Y j := by
    simp only [mulVec, dotProduct, gram_apply, mul_sum, sum_mul]
    apply sum_congr rfl
    intro a _
    have hh := E.coeff j z t hz a
    field_simp at hh
    unfold T
    linear_combination Y i a * hh
  have ht := E.tcoeff j z t hz
  rw [mulVec_sub, mulVec_single_one, mulVec_mulVec, E.stat] at hz
  have h := congrFun hz i
  simp only [Pi.sub_apply, Matrix.col, transpose_apply, Pi.smul_apply, smul_eq_mul,
    ← mulVec_mulVec, mulVec_diagonal, E.sign_eigen] at h
  change T * t = _ at ht
  change T * Q i j = _
  rw [sub_eq_iff_eq_add.mp h]
  linear_combination
    ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1) * multiplier Q Y i * s i) * ht +
    multiplier Q Y i * hdot

private theorem cost :
    signedCost Q s = weightedCost (fun i : Active Q => multiplier Q Y i)
      ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) (signedFactor Q s Y) := by
  ext i j
  have hg : gram (signedFactor Q s Y) i j = s i * s j * gram Y i j := by
    simp only [gram_apply, signedFactor, of_apply, mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  rw [weightedCost_apply, hg, E.sum_active (multiplier Q Y) (by intros; assumption)]
  apply (eq_div_iff E.mass.ne').2
  simp only [signedCost,of_apply]
  rw [show ∀ x y u v : ℝ, x*y*u*v = (v*y)*(x*u) from by intros; ring,
    E.original_cost]
  rw [add_mul,show ∀ a b c x y : ℝ, a*b*x*c*y*(x*y) = x*x*(y*y)*(a*b*c)
      from by intros; ring, E.sq, E.sq]
  ring

/-- Every vector annihilated by the optimal slack is a multiple of the same
sign pattern on the active indices. -/
private theorem kernel_line {x : ι → ℝ} (hx : diagonal (multiplier Q Y) *ᵥ x =
    (((Fintype.card κ : ℝ)-1) / Fintype.card κ) • (Q *ᵥ x)) :
    ∃ t : ℝ, ∀ i : Active Q, x i = t * s i := by
  obtain ⟨z,t,hz⟩ := rank_one_complement E.psd E.inj E.rank E.sign_ne E.orth x
  have hor := E.eigen_orth hx
  have h := congrArg (fun u => Yᵀ *ᵥ u) hz
  rw [mulVec_smul, E.orth, smul_zero, mulVec_sub, mulVec_sub, hor,
    mulVec_mulVec z Q Y, mulVec_mulVec, E.tight, smul_mulVec, one_mulVec, zero_sub,
    neg_eq_zero] at h
  have hk0 : (0 : ℝ) < Fintype.card κ := by linarith [E.hk]
  have hzero := (smul_eq_zero.mp h).resolve_left (div_pos E.mass hk0).ne'
  rw [hzero, mulVec_zero, sub_zero] at hz
  have hh : diagonal (multiplier Q Y) *ᵥ x = t • (diagonal (multiplier Q Y) *ᵥ s) := by
    rw [hx, E.sign_eq, hz, smul_comm]
  refine ⟨t, ?_⟩
  intro i
  apply mul_left_cancel₀ (E.weight_pos i).ne'
  have hi := congrFun hh i
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, mulVec_diagonal] at hi
  rw [hi,mul_left_comm]

omit [DecidableEq κ] in
private theorem active_nonempty : Nonempty (Active Q) := by
  by_contra hn
  have h : Q = 0 := by
    ext i j
    apply zero_cost_row E.psd i _ j
    by_contra hi
    exact hn ⟨⟨i,hi⟩⟩
  exact E.sign_ne (by rw [h,zero_mulVec])

private theorem unique (X : Matrix ι ι ℝ) (hX : X ∈ elliptope)
    (hv : pairing Q X = sdp Q) :
    X.submatrix (fun i : Active Q => i.val) (fun i : Active Q => i.val) =
      vecMulVec (fun i : Active Q => s i) (fun i : Active Q => s i) := by
  let A := diagonal (multiplier Q Y) - (((Fintype.card κ : ℝ)-1)/Fintype.card κ) • Q
  have hAX : A * X = 0 := by
    obtain ⟨U,rfl⟩ := psd_has_gram hX.1
    have hu : Feasible U := hX.2
    have he := certificate_equality E.psd E.unit E.width E.second.2 hu
      (E.equality.trans (by rw [objective,hv]))
    change A * U = 0 at he
    rw [gram, ← Matrix.mul_assoc, he, Matrix.zero_mul]
  ext i j
  have hc : A *ᵥ X.col j = 0 := by
    funext l
    exact congrFun (congrFun hAX l) j
  rw [show A = _ from rfl, sub_mulVec, smul_mulVec] at hc
  obtain ⟨t,ht⟩ := E.kernel_line (sub_eq_zero.mp hc)
  have hj : 1 = t * s j := by simpa only [Matrix.col, transpose_apply, hX.2] using ht j
  change X.col j i = s i * s j
  rw [ht i, show t = s j from by
    calc
      t = t * (s j * s j) := by rw [E.sq, mul_one]
      _ = s j := by rw [← mul_assoc, ← hj, one_mul], mul_comm]

omit [DecidableEq κ] in
private theorem signed_rank :
    (vecMulVec (fun i : Active Q => s i) (fun i : Active Q => s i)).rank = 1 := by
  let A := vecMulVec (fun i : Active Q => s i) (fun i : Active Q => s i)
  let i := Classical.choice E.active_nonempty
  let f : Unit → Active Q := fun _ => i
  have hh : A.submatrix f f = (1 : Matrix Unit Unit ℝ) := by
    ext ⟨⟩ ⟨⟩
    simp [A,f,vecMulVec_apply,E.sq]
  have hle := Matrix.rank_submatrix_le A f f
  rw [hh,Matrix.rank_one] at hle
  exact le_antisymm (rank_vecMulVec_le _ _) (by simpa using hle)

end EqualityData

/-- Proposition 4.3, forward direction. The support and signs are explicit.
Every optimal SDP solution has exactly the same rank-one principal submatrix
on the active indices, including when inactive rows occur. -/
theorem equality_classification (hQ : Q.PosSemidef) (hY : Feasible Y)
    (hk : 2 ≤ Fintype.card κ) (hr : Q.rank = Fintype.card κ + 1)
    (hso : SecondOrder Q Y)
    (he : objective Q Y = ((Fintype.card κ : ℝ) - 1) / Fintype.card κ * sdp Q) :
    ∃ s ∈ signVectors, binaryValue Q s = sdp Q ∧
      WeightedMoments (fun i : Active Q => multiplier Q Y i) (signedFactor Q s Y) ∧
      signedCost Q s = weightedCost (fun i : Active Q => multiplier Q Y i)
        ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) (signedFactor Q s Y) ∧
      (vecMulVec (fun i : Active Q => s i) (fun i : Active Q => s i)).rank = 1 ∧
      ∀ X ∈ elliptope, pairing Q X = sdp Q →
        X.submatrix (fun i : Active Q => i.val) (fun i : Active Q => i.val) =
          vecMulVec (fun i : Active Q => s i) (fun i : Active Q => s i) := by
  obtain ⟨s,E⟩ := equality_signs hQ hY hk hr hso he
  exact ⟨s,E.signs,E.optimal,E.moments,E.cost,E.signed_rank,E.unique⟩

/-- The sharp examples of Section 4, where the curvature bound is tight,
also attain the binary gap of Corollary 3.2. -/
theorem cost_rank_binary_gap_equality (hQ : Q.PosSemidef) (hY : Feasible Y)
    (hk : 2 ≤ Fintype.card κ) (hr : Q.rank = Fintype.card κ + 1)
    (hso : SecondOrder Q Y)
    (he : objective Q Y = ((Fintype.card κ : ℝ) - 1) / Fintype.card κ * sdp Q) :
    opt Q = sdp Q ∧ sdp Q - objective Q Y = opt Q / Fintype.card κ := by
  have hk' : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (by omega : 0 < Fintype.card κ)
  have hgap := cost_rank_binary_gap hQ hY hk hr hso
  rw [he] at hgap
  field_simp at hgap
  have ho : opt Q = sdp Q := le_antisymm (opt_le_sdp Q) (by linarith)
  refine ⟨ho, ?_⟩
  rw [he,ho]
  field_simp
  ring

end
end SharpPSD
