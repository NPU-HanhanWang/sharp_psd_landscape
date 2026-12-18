module

public import SharpPSD.FrameValues

/-! The explicit equal-weight axis and cube frame in Appendix A. -/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD

noncomputable section

variable (κ : Type*) [Fintype κ] [DecidableEq κ]

/-- Each signed axis has 2^k copies and each cube vertex has k^2 copies. -/
abbrev MomentRows :=
  ((κ × Bool) × Fin (2 ^ Fintype.card κ)) ⊕
    ((κ → Bool) × Fin (Fintype.card κ ^ 2))

theorem momentRows_card : Fintype.card (MomentRows κ) =
    Fintype.card κ * (Fintype.card κ + 2) * 2 ^ Fintype.card κ := by
  simp [MomentRows, Fintype.card_sum, Fintype.card_prod]
  ring

def sign (b : Bool) : ℝ := if b then 1 else -1

@[simp] private theorem sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

@[simp] private theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> norm_num [sign]

def axisRow (p : κ × Bool) : κ → ℝ := fun j => if j = p.1 then sign p.2 else 0

def cubeRow (flags : κ → Bool) : κ → ℝ :=
  fun j => (Real.sqrt (Fintype.card κ : ℝ))⁻¹ * sign (flags j)

def momentFrame : Matrix (MomentRows κ) κ ℝ :=
  of fun r => r.elim (fun p => axisRow κ p.1) (fun p => cubeRow κ p.1)

variable {κ}

omit [Fintype κ] in
private theorem flip_involutive (a : κ) :
    Function.Involutive (fun f : κ → Bool => Function.update f a (!f a)) := by
  intro f
  funext i
  by_cases h : i = a
  · subst i
    simp
  · simp [Function.update_of_ne h]

private def flipCoordinate (a : κ) : (κ → Bool) ≃ (κ → Bool) where
  toFun f := Function.update f a (!f a)
  invFun f := Function.update f a (!f a)
  left_inv := flip_involutive a
  right_inv := flip_involutive a

omit [Fintype κ] in
@[simp] private theorem flip_at (a : κ) (f : κ → Bool) :
    flipCoordinate a f a = !f a := by
  change Function.update f a (!f a) a = _
  simp

omit [Fintype κ] in
private theorem flip_elsewhere {a b : κ} (h : b ≠ a) (f : κ → Bool) :
    flipCoordinate a f b = f b := by
  change Function.update f a (!f a) b = _
  exact Function.update_of_ne h _ _

private theorem sum_zero_of_neg_comp {β : Type*} [Fintype β] (e : β ≃ β) (g : β → ℝ)
    (h : ∀ b, g (e b) = -g b) : ∑ b, g b = 0 := by
  have he := e.sum_comp g
  simp only [h, sum_neg_distrib] at he
  linarith

private theorem sum_design (f : (κ → ℝ) → ℝ) :
    ∑ r, f (momentFrame κ r) =
      (2 : ℝ) ^ Fintype.card κ * (∑ p, f (axisRow κ p)) +
        (Fintype.card κ : ℝ)^2 * (∑ flags, f (cubeRow κ flags)) := by
  have ha (p : (κ × Bool) × Fin (2 ^ Fintype.card κ)) :
      momentFrame κ (Sum.inl p) = axisRow κ p.1 := rfl
  have hc (p : (κ → Bool) × Fin (Fintype.card κ ^ 2)) :
      momentFrame κ (Sum.inr p) = cubeRow κ p.1 := rfl
  simp only [Fintype.sum_sum_type, ha, hc, Fintype.sum_prod_type,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_sum]

private theorem axis_unit (p : κ × Bool) :
    ∑ j, axisRow κ p j * axisRow κ p j = 1 := by
  simp [axisRow, ite_mul, mul_ite]

omit [DecidableEq κ] in
private theorem cube_unit (flags : κ → Bool) (hk : 0 < Fintype.card κ) :
    ∑ j, cubeRow κ flags j * cubeRow κ flags j = 1 := by
  let k : ℝ := Fintype.card κ
  have hk' : 0 < k := by change (0 : ℝ) < Fintype.card κ; exact_mod_cast hk
  have hs : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk'.le
  change ∑ j, ((Real.sqrt k)⁻¹ * sign (flags j)) * ((Real.sqrt k)⁻¹ * sign (flags j)) = 1
  simp_rw [show ∀ b : Bool, (Real.sqrt k)⁻¹ * sign b * ((Real.sqrt k)⁻¹ * sign b) =
      k⁻¹ by intro b; rw [mul_mul_mul_comm, sign_mul_self, mul_one, ← mul_inv, hs]]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using (mul_inv_cancel₀ hk'.ne')

theorem momentFrame_feasible (hk : 0 < Fintype.card κ) : Feasible (momentFrame κ) := by
  intro r
  rw [gram_apply]
  cases r with
  | inl p => exact axis_unit p.1
  | inr p => exact cube_unit p.1 hk

private def negateAxis : (κ × Bool) ≃ (κ × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv p := by simp
  right_inv p := by simp

private def negateCube : (κ → Bool) ≃ (κ → Bool) where
  toFun f j := !f j
  invFun f j := !f j
  left_inv f := funext fun j => Bool.not_not (f j)
  right_inv f := funext fun j => Bool.not_not (f j)

omit [Fintype κ] in
@[simp] private theorem axis_neg (p : κ × Bool) (j : κ) :
    axisRow κ (negateAxis p) j = -axisRow κ p j := by
  change (if j = p.1 then sign (!p.2) else 0) = -(if j = p.1 then sign p.2 else 0)
  split_ifs <;> simp

omit [DecidableEq κ] in
@[simp] private theorem cube_neg (f : κ → Bool) (j : κ) :
    cubeRow κ (negateCube f) j = -cubeRow κ f j := by
  simp [cubeRow, negateCube]

theorem momentFrame_first (j : κ) : ∑ r, momentFrame κ r j = 0 := by
  have h₁ := sum_zero_of_neg_comp negateAxis (fun p => axisRow κ p j) (fun p => axis_neg p j)
  have h₂ := sum_zero_of_neg_comp negateCube (fun p => cubeRow κ p j) (fun p => cube_neg p j)
  simpa [h₁, h₂] using sum_design (κ := κ) (fun y => y j)

theorem momentFrame_third (a b c : κ) :
    ∑ r, momentFrame κ r a * momentFrame κ r b * momentFrame κ r c = 0 := by
  have h₁ := sum_zero_of_neg_comp negateAxis (fun p => axisRow κ p a * axisRow κ p b * axisRow κ p c)
    (by intro p; simp)
  have h₂ := sum_zero_of_neg_comp negateCube (fun f => cubeRow κ f a * cubeRow κ f b * cubeRow κ f c)
    (by intro f; simp)
  simpa [h₁, h₂] using sum_design (κ := κ) (fun y => y a * y b * y c)

private theorem sum_axis_second (a b : κ) :
    ∑ p, axisRow κ p a * axisRow κ p b = if a = b then 2 else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases h : a = b
  · subst b
    simp [axisRow, ite_mul, mul_ite]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro s _
    by_cases ha : a = j
    · subst j
      simp [axisRow, Ne.symm h]
    · simp [axisRow, ha]

private theorem sum_sign_second (a b : κ) :
    ∑ f : κ → Bool, sign (f a) * sign (f b) = if a = b then (2 : ℝ)^Fintype.card κ else 0 := by
  by_cases h : a = b
  · subst b
    simp
  · rw [ite_eq_right h]
    apply sum_zero_of_neg_comp (flipCoordinate a)
    intro f
    simp [flip_elsewhere (Ne.symm h)]

theorem momentFrame_tight (hk : 0 < Fintype.card κ) : CenteredTight (momentFrame κ) := by
  refine ⟨momentFrame_feasible hk, momentFrame_first, ?_⟩
  let k : ℝ := Fintype.card κ
  have hk' : 0 < k := by change (0 : ℝ) < Fintype.card κ; exact_mod_cast hk
  have hs : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk'.le
  ext a b
  change ∑ r, momentFrame κ r a * momentFrame κ r b =
    ((Fintype.card (MomentRows κ) : ℝ) / k) * _
  rw [sum_design (fun y => y a * y b), sum_axis_second]
  have hCube : ∑ f, cubeRow κ f a * cubeRow κ f b = k⁻¹ *
      (∑ f : κ → Bool, sign (f a) * sign (f b)) := by
    simp only [cubeRow, mul_sum]
    apply sum_congr rfl
    intro f _
    change (Real.sqrt k)⁻¹ * sign (f a) * ((Real.sqrt k)⁻¹ * sign (f b)) = _
    rw [mul_mul_mul_comm, ← mul_inv, hs]
  rw [hCube, sum_sign_second, momentRows_card]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow, Matrix.one_apply]
  change (2 : ℝ)^Fintype.card κ * (if a = b then 2 else 0) +
    k^2 * (k⁻¹ * (if a = b then (2 : ℝ)^Fintype.card κ else 0)) =
    (k * (k+2) * (2 : ℝ)^Fintype.card κ / k) * (if a = b then 1 else 0)
  split_ifs <;> field_simp <;> ring

def delta (a b : κ) : ℝ := if a = b then 1 else 0

private def paired (a b c d : κ) : Prop :=
  (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)

private instance (a b c d : κ) : Decidable (paired a b c d) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _)))

omit [Fintype κ] in
private theorem delta_four (a b c d : κ) :
    delta a b * delta c d + delta a c * delta b d + delta a d * delta b c =
      (if a = b ∧ a = c ∧ a = d then 2 else 0) + (if paired a b c d then 1 else 0) := by
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c <;> by_cases had : a = d <;> simp_all [delta, paired]
    norm_num
  · by_cases hac : a = c
    · subst c
      simp [delta, paired, hab, Ne.symm hab]
    · by_cases had : a = d
      · subst d
        simp [delta, paired, hab, hac]
      · simp [delta, paired, hab, hac, had]

private theorem sum_axis_fourth (a b c d : κ) :
    ∑ p, axisRow κ p a * axisRow κ p b * axisRow κ p c * axisRow κ p d =
      if a = b ∧ a = c ∧ a = d then 2 else 0 := by
  by_cases h : a = b ∧ a = c ∧ a = d
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [Fintype.sum_prod_type]
    simp [axisRow, ite_mul, mul_ite]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    rintro ⟨i, s⟩ _
    by_cases ha : a = i
    · subst i
      by_cases hb : b = a <;> by_cases hc : c = a <;> by_cases hd : d = a <;>
        simp_all [axisRow]
    · simp [axisRow, ha]

private theorem sum_sign_fourth (a b c d : κ) :
    ∑ f : κ → Bool, sign (f a) * sign (f b) * sign (f c) * sign (f d) =
      if paired a b c d then (2 : ℝ)^Fintype.card κ else 0 := by
  by_cases hab : a = b
  · subst b
    simp only [sign_mul_self, one_mul]
    rw [sum_sign_second]
    by_cases hcd : c = d
    · simp [paired, hcd]
    · have hp : ¬ paired a a c d := by
        rintro (⟨_, h⟩ | ⟨hc, hd⟩ | ⟨hd, hc⟩)
        · exact hcd h
        · exact hcd (hc.symm.trans hd)
        · exact hcd (hc.symm.trans hd)
      simp [hcd, hp]
  · by_cases hac : a = c
    · subst c
      have h (f : κ → Bool) :
          sign (f a) * sign (f b) * sign (f a) * sign (f d) = sign (f b) * sign (f d) := by
        calc
          _ = (sign (f a) * sign (f a)) * (sign (f b) * sign (f d)) := by ring
          _ = _ := by simp
      simp only [h, sum_sign_second, paired, hab, false_and, false_or, true_and, Ne.symm hab,
        and_false, or_false]
    · by_cases had : a = d
      · subst d
        have h (f : κ → Bool) :
            sign (f a) * sign (f b) * sign (f c) * sign (f a) = sign (f b) * sign (f c) := by
          calc
            _ = (sign (f a) * sign (f a)) * (sign (f b) * sign (f c)) := by ring
            _ = _ := by simp
        simp only [h, sum_sign_second, paired, hab, hac, false_and, false_or, true_and]
      · have hp : ¬ paired a b c d := by simp [paired, hab, hac, had]
        rw [ite_eq_right hp]
        apply sum_zero_of_neg_comp (flipCoordinate a)
        intro f
        simp [flip_elsewhere (Ne.symm hab), flip_elsewhere (Ne.symm hac), flip_elsewhere (Ne.symm had)]

variable {ι : Type*} [Fintype ι]

def ThirdMoment (Y : Matrix ι κ ℝ) : Prop :=
  ∀ a b c, ∑ i, Y i a * Y i b * Y i c = 0

def FourthMoment (Y : Matrix ι κ ℝ) : Prop :=
  ∀ a b c d, ∑ i, Y i a * Y i b * Y i c * Y i d =
    (Fintype.card ι : ℝ) / ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) + 2)) *
      (delta a b * delta c d + delta a c * delta b d + delta a d * delta b c)

theorem momentFrame_fourth (hk : 0 < Fintype.card κ) : FourthMoment (momentFrame κ) := by
  intro a b c d
  let k : ℝ := Fintype.card κ
  have hk' : 0 < k := by change (0 : ℝ) < Fintype.card κ; exact_mod_cast hk
  have hs : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk'.le
  rw [sum_design (fun y => y a * y b * y c * y d), sum_axis_fourth]
  have hCube : ∑ f, cubeRow κ f a * cubeRow κ f b * cubeRow κ f c * cubeRow κ f d =
      (k⁻¹)^2 * ∑ f : κ → Bool, sign (f a) * sign (f b) * sign (f c) * sign (f d) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro f _
    let t := (Real.sqrt k)⁻¹
    have ht : t*t = k⁻¹ := by change (Real.sqrt k)⁻¹ * (Real.sqrt k)⁻¹ = _; rw [← mul_inv, hs]
    change t * sign (f a) * (t * sign (f b)) * (t * sign (f c)) * (t * sign (f d)) = _
    rw [← ht]
    ring
  rw [hCube, sum_sign_fourth, momentRows_card, delta_four]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow]
  change (2 : ℝ)^Fintype.card κ * _ + k^2 * ((k⁻¹)^2 * _) =
    (k * (k+2) * (2 : ℝ)^Fintype.card κ / (k*(k+2))) * _
  have hcoef : k^2 * (k⁻¹)^2 = 1 := by field_simp
  have hnorm : k * (k+2) * (2 : ℝ)^Fintype.card κ / (k*(k+2)) =
      (2 : ℝ)^Fintype.card κ := by field_simp
  rw [← mul_assoc (k^2), hcoef, one_mul, hnorm]
  split_ifs <;> ring

/-- Appendix A with the manuscript's exact row count and moment equations. -/
theorem explicit_moment_frame (hk : 2 ≤ Fintype.card κ) :
    CenteredTight (momentFrame κ) ∧ ThirdMoment (momentFrame κ) ∧ FourthMoment (momentFrame κ) ∧
      Fintype.card (MomentRows κ) = Fintype.card κ * (Fintype.card κ + 2) * 2 ^ Fintype.card κ :=
  ⟨momentFrame_tight (by omega), momentFrame_third, momentFrame_fourth (by omega), momentRows_card κ⟩

end
end SharpPSD
