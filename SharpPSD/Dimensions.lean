module

public import SharpPSD.Spectrum
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Dimensions of the modeled tangent space and the matrix parameter spaces
for the eigenspaces in Appendix A (spherical fourth moments). -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def tangentConstraint (Y : Matrix ι κ ℝ) : Matrix ι κ ℝ →ₗ[ℝ] (ι → ℝ) where
  toFun V := rowInner Y V
  map_add' V W := by
    funext i
    simp only [rowInner, Matrix.add_apply, mul_add, sum_add_distrib, Pi.add_apply]
  map_smul' c V := by
    funext i
    simp only [rowInner, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
      mul_left_comm (Y i _) c, ← mul_sum, RingHom.id_apply]

def tangentSpace (Y : Matrix ι κ ℝ) : Submodule ℝ (Matrix ι κ ℝ) :=
  (tangentConstraint Y).ker

omit [Fintype ι] in
theorem mem_tangentSpace (Y V : Matrix ι κ ℝ) : V ∈ tangentSpace Y ↔ Tangent Y V := by
  change (rowInner Y V = 0) ↔ _
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

theorem tangentSpace_finrank {Y : Matrix ι κ ℝ} (hY : Feasible Y) :
    Module.finrank ℝ (tangentSpace Y) = Fintype.card ι * (Fintype.card κ - 1) := by
  have hr : (tangentConstraint Y).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro b
    refine ⟨of fun i a => b i * Y i a, ?_⟩
    funext i
    change ∑ a, Y i a * (b i * Y i a) = b i
    have hi : ∑ a, Y i a * Y i a = 1 := hY i
    simp_rw [mul_left_comm (Y i _) (b i), ← mul_sum, hi, mul_one]
  have h := (tangentConstraint Y).finrank_range_add_finrank_ker
  rw [hr, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_matrix] at h
  simp only [Module.finrank_self, mul_one] at h
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  change Module.finrank ℝ (tangentConstraint Y).ker = _
  omega

variable (κ)

def skewMatrices : Submodule ℝ (Matrix κ κ ℝ) :=
  ((transposeLinearEquiv κ κ ℝ ℝ).toLinearMap + LinearMap.id).ker

def symmetricMatrices : Submodule ℝ (Matrix κ κ ℝ) :=
  ((transposeLinearEquiv κ κ ℝ ℝ).toLinearMap - LinearMap.id).ker

def traceFreeSymmetric : Submodule ℝ (Matrix κ κ ℝ) :=
  symmetricMatrices κ ⊓ (traceLinearMap κ ℝ ℝ).ker

variable {κ}

omit [Fintype κ] in
@[simp] theorem mem_skewMatrices (B : Matrix κ κ ℝ) : B ∈ skewMatrices κ ↔ Bᵀ = -B := by
  change Bᵀ + B = 0 ↔ _
  exact eq_neg_iff_add_eq_zero.symm

omit [Fintype κ] in
@[simp] theorem mem_symmetricMatrices (B : Matrix κ κ ℝ) :
    B ∈ symmetricMatrices κ ↔ Bᵀ = B := by
  change Bᵀ - B = 0 ↔ _
  exact sub_eq_zero

@[simp] theorem mem_traceFreeSymmetric (B : Matrix κ κ ℝ) :
    B ∈ traceFreeSymmetric κ ↔ Bᵀ = B ∧ B.trace = 0 := by
  change B ∈ symmetricMatrices κ ∧ B.trace = 0 ↔ _
  rw [mem_symmetricMatrices]

section OrderedCoordinates

variable [LinearOrder κ]

private abbrev Upper (κ : Type*) [LT κ] := {p : κ × κ // p.1 < p.2}

private def upperMap : skewMatrices κ →ₗ[ℝ] (Upper κ → ℝ) where
  toFun V p := V.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype κ] in
private theorem upperMap_bijective : Function.Bijective (upperMap (κ := κ)) := by
  constructor
  · intro A B h
    apply Subtype.ext
    ext i j
    have hsA := (mem_skewMatrices A.1).mp A.2
    have hsB := (mem_skewMatrices B.1).mp B.2
    have antiA (a b : κ) : A.1 b a = -A.1 a b := congrFun (congrFun hsA a) b
    have antiB (a b : κ) : B.1 b a = -B.1 a b := congrFun (congrFun hsB a) b
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact congrFun h ⟨(i,j),hlt⟩
    · subst j
      have h1 := antiA i i
      have h2 := antiB i i
      change A.1 i i = B.1 i i
      linarith
    · have hh : A.1 j i = B.1 j i := congrFun h ⟨(j,i),hgt⟩
      change A.1 i j = B.1 i j
      rw [antiA j i, antiB j i, hh]
  · intro f
    let B : Matrix κ κ ℝ := of fun i j =>
      if hij : i < j then f ⟨(i,j), hij⟩ else if hji : j < i then -f ⟨(j,i),hji⟩ else 0
    have hB : Bᵀ = -B := by
      ext i j
      rcases lt_trichotomy i j with hij | heq | hji
      · simp [B, hij, not_lt_of_gt hij]
      · subst j
        simp [B]
      · simp [B, hji, not_lt_of_gt hji]
    refine ⟨⟨B, (mem_skewMatrices B).mpr hB⟩, ?_⟩
    funext p
    change B p.1.1 p.1.2 = f p
    simp [B, p.2]

private def upperPairOffDiag :
    Upper κ ⊕ Upper κ ≃ {p : κ × κ // p.1 ≠ p.2} where
  toFun := Sum.elim (fun p => ⟨p.1, p.2.ne⟩) (fun p => ⟨p.1.swap, p.2.ne'⟩)
  invFun p := if h : p.1.1 < p.1.2 then Sum.inl ⟨p.1,h⟩
    else Sum.inr ⟨p.1.swap, lt_of_le_of_ne (le_of_not_gt h) p.2.symm⟩
  left_inv p := by
    rcases p with p | p
    · simp [p.2]
    · simp [not_lt_of_gt p.2]
  right_inv p := by
    dsimp only
    split_ifs <;> rfl

private theorem upper_count :
    2 * Fintype.card (Upper κ) = Fintype.card κ * (Fintype.card κ-1) := by
  let diagEquiv : κ ≃ {p : κ × κ // p.1 = p.2} :=
    { toFun := fun j => ⟨(j,j),rfl⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨i,j⟩,h⟩ => by dsimp at h; subst j; rfl }
  have he := Fintype.card_congr (upperPairOffDiag (κ := κ))
  rw [Fintype.card_sum, Fintype.card_subtype_compl, ← Fintype.card_congr diagEquiv,
    Fintype.card_prod] at he
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

private theorem twice_finrank_skew :
    2 * Module.finrank ℝ (skewMatrices κ) = Fintype.card κ * (Fintype.card κ-1) := by
  rw [(LinearEquiv.ofBijective _ upperMap_bijective).finrank_eq, Module.finrank_fintype_fun_eq_card]
  exact upper_count

theorem skewMatrices_finrank :
    Module.finrank ℝ (skewMatrices κ) = Fintype.card κ * (Fintype.card κ-1)/2 := by
  have h := twice_finrank_skew (κ := κ)
  omega

end OrderedCoordinates

private def matrixPartsSum : (skewMatrices κ × symmetricMatrices κ) →ₗ[ℝ] Matrix κ κ ℝ where
  toFun p := p.1.1 + p.2.1
  map_add' p q := by change (p.1.1+q.1.1)+(p.2.1+q.2.1) = _; change _ = (p.1.1+p.2.1)+(q.1.1+q.2.1); abel
  map_smul' c p := by change c • p.1.1 + c • p.2.1 = c • (p.1.1+p.2.1); rw [smul_add]

omit [Fintype κ] in
private theorem parts_bijective : Function.Bijective (matrixPartsSum (κ := κ)) := by
  constructor
  · rintro ⟨R,S⟩ ⟨R',S'⟩ h
    change R.1 + S.1 = R'.1 + S'.1 at h
    have ht := congrArg Matrix.transpose h
    simp only [transpose_add, (mem_skewMatrices _).mp R.2, (mem_skewMatrices _).mp R'.2,
      (mem_symmetricMatrices _).mp S.2, (mem_symmetricMatrices _).mp S'.2] at ht
    apply Prod.ext <;> apply Subtype.ext <;> ext i j
    all_goals
      have h1 := congrFun (congrFun h i) j
      have h2 := congrFun (congrFun ht i) j
      simp only [Matrix.add_apply, Matrix.neg_apply] at h1 h2
      linarith
  · intro B
    let R := (1/2 : ℝ) • (B-Bᵀ)
    let S := (1/2 : ℝ) • (B+Bᵀ)
    have hR : Rᵀ = -R := by
      simp only [R, transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]
    have hS : Sᵀ = S := by
      simp only [S, transpose_smul, transpose_add, transpose_transpose, add_comm]
    refine ⟨(⟨R, (mem_skewMatrices R).mpr hR⟩, ⟨S, (mem_symmetricMatrices S).mpr hS⟩), ?_⟩
    change R+S = B
    ext i j
    simp only [R, S, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring

theorem symmetricMatrices_finrank [LinearOrder κ] :
    Module.finrank ℝ (symmetricMatrices κ) = Fintype.card κ * (Fintype.card κ+1)/2 := by
  have hs := (LinearEquiv.ofBijective _ (parts_bijective (κ := κ))).finrank_eq
  rw [Module.finrank_prod, Module.finrank_matrix] at hs
  simp only [Module.finrank_self, mul_one] at hs
  have ht := twice_finrank_skew (κ := κ)
  simp only [Nat.mul_add, Nat.mul_sub_left_distrib, Nat.mul_one] at ht ⊢
  have hk : Fintype.card κ ≤ Fintype.card κ * Fintype.card κ := by
    rcases Nat.eq_zero_or_pos (Fintype.card κ) with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_left _ h
  omega

variable [DecidableEq κ]

private theorem traceFree_rank_add_one [Nonempty κ] :
    Module.finrank ℝ (traceFreeSymmetric κ) + 1 = Module.finrank ℝ (symmetricMatrices κ) := by
  let tr := (traceLinearMap κ ℝ ℝ).comp (symmetricMatrices κ).subtype
  have htr : tr.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    let c := x / (Fintype.card κ : ℝ)
    have hs : (c • (1 : Matrix κ κ ℝ)) ∈ symmetricMatrices κ := by simp
    refine ⟨⟨_, hs⟩, ?_⟩
    change (c • (1 : Matrix κ κ ℝ)).trace = x
    rw [trace_smul, trace_one, smul_eq_mul]
    have hk : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    exact div_mul_cancel₀ _ hk.ne'
  have h := tr.finrank_range_add_finrank_ker
  rw [htr, finrank_top, Module.finrank_self] at h
  let e : traceFreeSymmetric κ ≃ₗ[ℝ] tr.ker :=
    { toFun B := ⟨⟨B.1,B.2.1⟩,B.2.2⟩
      invFun B := ⟨B.1.1,B.1.2,B.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq]
  omega

theorem traceFreeSymmetric_finrank [Nonempty κ] [LinearOrder κ] :
    Module.finrank ℝ (traceFreeSymmetric κ) = Fintype.card κ * (Fintype.card κ+1)/2 - 1 := by
  have h := traceFree_rank_add_one (κ := κ)
  rw [symmetricMatrices_finrank] at h
  omega

def zeroMomentSpace (Y : Matrix ι κ ℝ) : Submodule ℝ (Matrix ι κ ℝ) where
  carrier := {V | Tangent Y V ∧ (∀ j, ∑ i, V i j = 0) ∧ Yᵀ*V = 0}
  zero_mem' := by simp [Tangent]
  add_mem' := by
    rintro U V ⟨hU, hUm, hUc⟩ ⟨hV, hVm, hVc⟩
    refine ⟨fun i => ?_, fun j => ?_, ?_⟩
    · simp only [Matrix.add_apply, mul_add, sum_add_distrib, hU i, hV i, add_zero]
    · simp only [Matrix.add_apply, sum_add_distrib, hUm j, hVm j, add_zero]
    · rw [Matrix.mul_add, hUc, hVc, add_zero]
  smul_mem' := by
    rintro c V ⟨hV, hmean, hcross⟩
    refine ⟨fun i => ?_, fun j => ?_, ?_⟩
    · simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm (Y i _) c, ← mul_sum, hV i, mul_zero]
    · simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum, hmean j, mul_zero]
    · rw [Matrix.mul_smul, hcross, smul_zero]

def constantModeMap (Y : Matrix ι κ ℝ) : (κ → ℝ) →ₗ[ℝ] Matrix ι κ ℝ where
  toFun := constantMode Y
  map_add' _ _ := tangentProject_add _ _ _
  map_smul' _ _ := tangentProject_smul _ _ _

def rotationModeMap (Y : Matrix ι κ ℝ) : skewMatrices κ →ₗ[ℝ] Matrix ι κ ℝ where
  toFun R := Y*R.1
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

def symmetricModeMap (Y : Matrix ι κ ℝ) : traceFreeSymmetric κ →ₗ[ℝ] Matrix ι κ ℝ where
  toFun S := symmetricMode Y S.1
  map_add' S T := by
    change tangentProject Y (Y*(S.1+T.1)) = _
    rw [Matrix.mul_add, tangentProject_add]
    rfl
  map_smul' c S := by
    change tangentProject Y (Y*(c • S.1)) = _
    rw [Matrix.mul_smul, tangentProject_smul]
    rfl

variable [Nonempty ι] [Nonempty κ]

omit [Nonempty κ] in
private theorem constantModeMap_injective {Y : Matrix ι κ ℝ} (hY : CenteredTight Y)
    (hk : 2 ≤ Fintype.card κ) : Function.Injective (constantModeMap Y) := by
  intro b b' h
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hk2 : (2:ℝ) ≤ Fintype.card κ := by exact_mod_cast hk
  have hk0 : (0:ℝ) < Fintype.card κ := by linarith
  have hρ : 0 < (Fintype.card ι : ℝ) - (Fintype.card ι : ℝ) / Fintype.card κ := by
    rw [sub_pos, div_lt_iff₀ hk0]
    nlinarith
  funext j
  have hh := congrArg (fun V : Matrix ι κ ℝ => ∑ i, V i j) h
  change ∑ i, constantMode Y b i j = ∑ i, constantMode Y b' i j at hh
  rw [columnSum_constantMode hY, columnSum_constantMode hY] at hh
  exact mul_left_cancel₀ hρ.ne' hh

private theorem rotationModeMap_injective {Y : Matrix ι κ ℝ} (hY : CenteredTight Y) :
    Function.Injective (rotationModeMap Y) := by
  intro R R' h
  apply Subtype.ext
  have hh := congrArg (Yᵀ * ·) h
  change Yᵀ * (Y*R.1) = Yᵀ * (Y*R'.1) at hh
  rw [transpose_mul_rotation hY, transpose_mul_rotation hY] at hh
  ext i j
  exact mul_left_cancel₀ (by positivity : (Fintype.card ι : ℝ)/Fintype.card κ ≠ 0)
    (congrFun (congrFun hh i) j)

private theorem symmetricModeMap_injective {Y : Matrix ι κ ℝ} (hY : CenteredTight Y)
    (h4 : FourthMoment Y) : Function.Injective (symmetricModeMap Y) := by
  intro S S' h
  apply Subtype.ext
  have hh := congrArg (Yᵀ * ·) h
  have hk : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  change Yᵀ * symmetricMode Y S.1 = Yᵀ * symmetricMode Y S'.1 at hh
  have hS := (mem_traceFreeSymmetric _).mp S.2
  have hS' := (mem_traceFreeSymmetric _).mp S'.2
  rw [transpose_mul_symmetricMode hY h4 hS.1 hS.2 hk,
    transpose_mul_symmetricMode hY h4 hS'.1 hS'.2 hk] at hh
  ext i j
  exact mul_left_cancel₀ (by positivity : (Fintype.card ι : ℝ)/(Fintype.card κ+2) ≠ 0)
    (congrFun (congrFun hh i) j)

private abbrev ModeParams (Y : Matrix ι κ ℝ) :=
  (κ → ℝ) × (skewMatrices κ × (traceFreeSymmetric κ × zeroMomentSpace Y))

private def modeSumValue (Y : Matrix ι κ ℝ) (p : ModeParams Y) : Matrix ι κ ℝ :=
  constantModeMap Y p.1 + (rotationModeMap Y p.2.1 +
    (symmetricModeMap Y p.2.2.1 + (zeroMomentSpace Y).subtype p.2.2.2))

omit [DecidableEq κ] [Nonempty ι] [Nonempty κ] in
private theorem modeSum_tangent {Y : Matrix ι κ ℝ} (hY : Feasible Y) (p : ModeParams Y) :
    modeSumValue Y p ∈ tangentSpace Y := by
  obtain ⟨b,R,S,Z⟩ := p
  apply (mem_tangentSpace _ _).mpr
  intro i
  have hC (i : ι) : ∑ a, Y i a * constantMode Y b i a = 0 :=
    tangentProject_tangent hY (rowConstant b) i
  have hR (i : ι) : ∑ a, Y i a * (Y*R.1) i a = 0 :=
    rotationMode_tangent Y ((mem_skewMatrices _).mp R.2) i
  have hA (i : ι) : ∑ a, Y i a * symmetricMode Y S.1 i a = 0 :=
    tangentProject_tangent hY (Y*S.1) i
  have hZ (i : ι) : ∑ a, Y i a * Z.1 i a = 0 := Z.2.1 i
  change ∑ a, Y i a * ((constantMode Y b + (Y*R.1 + (symmetricMode Y S.1 + Z.1))) i a) = 0
  simp only [Matrix.add_apply, mul_add, sum_add_distrib, hC i, hR i, hA i, hZ i, add_zero]

private def modeSum {Y : Matrix ι κ ℝ} (hY : Feasible Y) :
    ModeParams Y →ₗ[ℝ] tangentSpace Y where
  toFun p := ⟨modeSumValue Y p, modeSum_tangent hY p⟩
  map_add' p q := by
    apply Subtype.ext
    change modeSumValue Y (p+q) = modeSumValue Y p + modeSumValue Y q
    simp only [modeSumValue, Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' c p := by
    apply Subtype.ext
    change modeSumValue Y (c • p) = c • modeSumValue Y p
    simp only [modeSumValue, Prod.smul_fst, Prod.smul_snd, map_smul, smul_add]

private theorem modeSum_bijective {Y : Matrix ι κ ℝ} (hY : CenteredTight Y)
    (h3 : ThirdMoment Y) (h4 : FourthMoment Y) (hk : 2 ≤ Fintype.card κ) :
    Function.Bijective (modeSum hY.feasible) := by
  constructor
  · suffices hzero : ∀ p : ModeParams Y, modeSum hY.feasible p = 0 → p = 0 by
      intro p q hpq
      have hh := hzero (p+(-1:ℝ)•q) (by
        rw [map_add, map_smul, hpq]
        apply Subtype.ext
        ext i j
        change _ + (-1:ℝ) * _ = 0
        ring)
      have hneg : (-1:ℝ) • q = -q := neg_one_smul ℝ q
      rw [hneg] at hh
      exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hh)
    rintro ⟨b,R,S,Z⟩ h
    have hh := congrArg Subtype.val h
    let C := constantMode Y b
    let L := Y*R.1
    let A := symmetricMode Y S.1
    change C + (L + (A + Z.1)) = 0 at hh
    have htC : Tangent Y C := tangentProject_tangent hY.feasible _
    have htL : Tangent Y L := rotationMode_tangent Y ((mem_skewMatrices _).mp R.2)
    have htA : Tangent Y A := tangentProject_tangent hY.feasible _
    have hLC : pairing L C = 0 :=
      constant_mode_orthogonal htL (columnSum_rotationMode hY.centered R.1) b
    have hAC : pairing A C = 0 :=
      constant_mode_orthogonal htA (columnSum_symmetricMode hY.centered h3 S.1) b
    have hZC : pairing Z.1 C = 0 := constant_mode_orthogonal Z.2.1 Z.2.2.1 b
    have hLA : pairing L A = 0 :=
      rotation_symmetric_orthogonal hY ((mem_skewMatrices _).mp R.2) ((mem_traceFreeSymmetric _).mp S.2).1
    have hZL : pairing Z.1 L = 0 := linear_mode_orthogonal Z.2.2.2 R.1
    have hZA : pairing Z.1 A = 0 := by
      rw [show A = tangentProject Y (Y*S.1) from rfl, pairing_tangentProject Z.2.1]
      exact linear_mode_orthogonal Z.2.2.2 S.1
    have eC := congrArg (fun V => pairing V C) hh
    have eL := congrArg (fun V => pairing V L) hh
    have eA := congrArg (fun V => pairing V A) hh
    have zC : C = 0 := (pairing_self_eq_zero C).mp (by
      simpa only [pairing_add_left, hLC, hAC, hZC, add_zero, pairing_comm 0 C, pairing_zero_right] using eC)
    have zL : L = 0 := (pairing_self_eq_zero L).mp (by
      simpa only [pairing_add_left, zC, pairing_comm 0 L, pairing_zero_right, pairing_comm A L,
        hLA, hZL, add_zero, zero_add] using eL)
    have zA : A = 0 := (pairing_self_eq_zero A).mp (by
      simpa only [pairing_add_left, zC, zL, pairing_comm 0 A, pairing_zero_right,
        hZA, add_zero, zero_add] using eA)
    have zZ : Z.1 = 0 := by simpa only [zC, zL, zA, zero_add] using hh
    have eb : b = 0 := constantModeMap_injective hY hk (by
      rw [map_zero]
      exact zC)
    have eR : R = 0 := rotationModeMap_injective hY (by
      rw [map_zero]
      exact zL)
    have eS : S = 0 := symmetricModeMap_injective hY h4 (by
      rw [map_zero]
      exact zA)
    have eZ : Z = 0 := Subtype.ext zZ
    rw [eb, eR, eS, eZ]
    rfl
  · intro V
    obtain ⟨b,R,S,Z,hR,hS,hSt,hZT,hZm,hZc,hV⟩ :=
      tangent_mode_decomposition hY h3 h4 hk ((mem_tangentSpace _ _).mp V.2)
    let Rs : skewMatrices κ := ⟨R,(mem_skewMatrices R).mpr hR⟩
    let Ss : traceFreeSymmetric κ := ⟨S,(mem_traceFreeSymmetric S).mpr ⟨hS,hSt⟩⟩
    let Zs : zeroMomentSpace Y := ⟨Z, hZT,hZm,hZc⟩
    refine ⟨(b,Rs,Ss,Zs), Subtype.ext ?_⟩
    change constantMode Y b + (Y*R + (symmetricMode Y S + Z)) = V.1
    simpa only [add_assoc] using hV.symm

/-- The multiplicities in Appendix A (spherical fourth moments), expressed as dimensions of the
orthogonal invariant summands. These remain the summand dimensions if
some of the displayed eigenvalues coincide. -/
theorem mode_dimensions [LinearOrder κ] {Y : Matrix ι κ ℝ} (hY : CenteredTight Y)
    (h3 : ThirdMoment Y) (h4 : FourthMoment Y) (hk : 2 ≤ Fintype.card κ) :
    Module.finrank ℝ (constantModeMap Y).range = Fintype.card κ ∧
    Module.finrank ℝ (rotationModeMap Y).range = Fintype.card κ * (Fintype.card κ-1)/2 ∧
    Module.finrank ℝ (symmetricModeMap Y).range = Fintype.card κ * (Fintype.card κ+1)/2 - 1 ∧
    Module.finrank ℝ (zeroMomentSpace Y) =
      Fintype.card ι * (Fintype.card κ-1) - (Fintype.card κ ^ 2 + Fintype.card κ - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj (constantModeMap_injective hY hk),
      Module.finrank_fintype_fun_eq_card]
  · rw [LinearMap.finrank_range_of_inj (rotationModeMap_injective hY), skewMatrices_finrank]
  · rw [LinearMap.finrank_range_of_inj (symmetricModeMap_injective hY h4), traceFreeSymmetric_finrank]
  · have ht := (LinearEquiv.ofBijective _ (modeSum_bijective hY h3 h4 hk)).finrank_eq
    have hs := (LinearEquiv.ofBijective _ (parts_bijective (κ := κ))).finrank_eq
    rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one] at hs
    change Module.finrank ℝ ((κ → ℝ) × (skewMatrices κ ×
      (traceFreeSymmetric κ × zeroMomentSpace Y))) = Module.finrank ℝ (tangentSpace Y) at ht
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      tangentSpace_finrank hY.feasible] at ht
    have hf := traceFree_rank_add_one (κ := κ)
    rw [pow_two]
    omega

end
end SharpPSD
