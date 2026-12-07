module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaqi Liao, "EKR Results for Cuspidal
Representations of GL_2(q)" ("EKR Results for Some Cuspidal Representations"),
arXiv:2610.38472 (v3), https://arxiv.org/abs/2610.38472. Original paper copyright (c) 2026
Jiaqi Liao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_38472.CharacterSums
public import Papers.arxiv_2610_38472.FixedSpaceEta

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.RingTheory.Norm.Basic
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Case 4 Spectral Weight, Eigenvalues, and Upper Bound

This module formalizes Section 4.4 (`\label{case4}`, `Proposition \ref{last}`, and `Remark 4.3`)
of `arXiv:2610.38472v3` for the odd-`q`, `χ(-1) = -1` regime:

1. **Torus weight `case4U` (`u(z)`)**: piecewise weight on `Kˣ` depending on
   `TauCeti.cyclicLog ω hω z` modulo `2 * ℓ`, invariant under inversion and (for odd `q`, odd `m`)
   under Frobenius `z ↦ z ^ q`.
2. **Class-function weight `case4Weight` (`w(g)`)**: conjugation-invariant symmetric real weight
   across the four `GL₂(F)` conjugacy class families `c₁, c₂, c₃, c₄`.
3. **Adjacency (`case4Weight_eq_zero_of_le_eta`)**: `t ≤ eta ρ g → case4Weight ... g = 0` for
   `k = minDvdThreshold q t`.
4. **Torus character sums & `Proposition \ref{last}`**: evaluation of `sum_norm_mul_case4U`,
   `sum_cuspidal_mul_case4U`, and `charEigenvalue` on all four irreducible character families
   (`L_α`, `S_α`, `P_{α,β}`, `W_λ`).
5. **Remark 4.3 & Hoffman upper bound (`card_le_case4`)**:
   `spectrum ℝ (groupDiffMatrix w) ⊆ [-1, ∞)`, row sum `k * ℓ * (q + 1) - 1`, and
   `S.ncard ≤ |GL₂(F)| / (k * ℓ * (q + 1))`.

## Main declarations

* `Papers.arxiv_2610_38472.case4U`, `Papers.arxiv_2610_38472.case4U_pow_card`,
  `Papers.arxiv_2610_38472.case4U_inv`.
* `Papers.arxiv_2610_38472.case4Weight`, `Papers.arxiv_2610_38472.case4Weight_gl2C1`,
  `Papers.arxiv_2610_38472.case4Weight_gl2C2`, `Papers.arxiv_2610_38472.case4Weight_gl2C3`,
  `Papers.arxiv_2610_38472.case4Weight_gl2C4`,
  `Papers.arxiv_2610_38472.isSymmGroupWeight_case4Weight`.
* `Papers.arxiv_2610_38472.case4Weight_eq_zero_of_le_eta`.
* `Papers.arxiv_2610_38472.sum_norm_mul_case4U`,
  `Papers.arxiv_2610_38472.sum_cuspidal_mul_case4U`.
* `Papers.arxiv_2610_38472.charEigenvalue_case4Weight_GL2Linear`,
  `Papers.arxiv_2610_38472.charEigenvalue_case4Weight_GL2SteinbergTwist`,
  `Papers.arxiv_2610_38472.charEigenvalue_case4Weight_GL2PrincipalSeries`,
  `Papers.arxiv_2610_38472.charEigenvalue_case4Weight_GL2CuspidalVirtualCharacter`.
* `Papers.arxiv_2610_38472.spectrum_real_groupDiffMatrix_case4Weight_subset_Ici`,
  `Papers.arxiv_2610_38472.card_le_case4`.

## Source correspondence

Corresponds to `EKR06.tex` (`arXiv:2610.38472v3`):
* Section 4.4 (`\label{case4}`, lines 414–513).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2610_38472

open _root_.Matrix

/-! ### 1. Torus Weight `case4U` (`u(z)`) -/

section Case4UDefs

/-- Torus weight `u(z)` from Section 4.4 on `Kˣ`. -/
noncomputable def case4U (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
    [Algebra.IsQuadraticExtension F K] (ω : Kˣ) (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (χ : Kˣ →* ℂˣ) (k : ℕ) (z : Kˣ) : ℝ :=
  let _ : Finite K := Module.finite_of_finite F
  let ℓ := charImgCard F K χ
  let m := charKerCard F K χ
  let q : ℝ := Fintype.card F
  let a := TauCeti.cyclicLog ω hω z
  if a % (2 * ℓ) = 0 then 0
  else if a % (2 * ℓ) = ℓ then (2 / ((m : ℝ) * q)) * ((k : ℝ) / (q - 1) + 1 / (q + 1))
  else (k : ℝ) / ((m : ℝ) * q * (q - 1))

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

/-- Definitional expansion of `case4U`. -/
theorem case4U_def [Finite K] (ω : Kˣ) (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (χ : Kˣ →* ℂˣ) (k : ℕ) (z : Kˣ) :
    case4U F K ω hω χ k z =
      let ℓ := charImgCard F K χ
      let m := charKerCard F K χ
      let q : ℝ := Fintype.card F
      let a := TauCeti.cyclicLog ω hω z
      if a % (2 * ℓ) = 0 then 0
      else if a % (2 * ℓ) = ℓ then (2 / ((m : ℝ) * q)) * ((k : ℝ) / (q - 1) + 1 / (q + 1))
      else (k : ℝ) / ((m : ℝ) * q * (q - 1)) := by
  let _ : Finite K := Module.finite_of_finite F
  rw [case4U]

/-- Evaluation of `case4U` when `2 * ℓ ∣ log_ω z`. -/
theorem case4U_apply_mod_zero [Finite K] {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (χ : Kˣ →* ℂˣ) (k : ℕ) {z : Kˣ}
    (hz : TauCeti.cyclicLog ω hω z % (2 * charImgCard F K χ) = 0) :
    case4U F K ω hω χ k z = 0 := by
  rw [case4U_def]; simp [hz]

/-- Evaluation of `case4U` when `log_ω z ≡ ℓ (mod 2ℓ)`. -/
theorem case4U_apply_mod_half [Finite K] {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (χ : Kˣ →* ℂˣ) (k : ℕ) {z : Kˣ}
    (hz : TauCeti.cyclicLog ω hω z % (2 * charImgCard F K χ) = charImgCard F K χ) :
    case4U F K ω hω χ k z =
      (2 / ((charKerCard F K χ : ℝ) * Fintype.card F)) *
        ((k : ℝ) / ((Fintype.card F : ℝ) - 1) + 1 / ((Fintype.card F : ℝ) + 1)) := by
  rw [case4U_def]; simp [hz, (charImgCard_pos χ).ne']

/-- Evaluation of `case4U` when `ℓ ∤ log_ω z`. -/
theorem case4U_apply_not_dvd [Finite K] {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (χ : Kˣ →* ℂˣ) (k : ℕ) {z : Kˣ}
    (hz : ¬ charImgCard F K χ ∣ TauCeti.cyclicLog ω hω z) :
    case4U F K ω hω χ k z =
      (k : ℝ) / ((charKerCard F K χ : ℝ) * Fintype.card F * ((Fintype.card F : ℝ) - 1)) := by
  have hm0 : TauCeti.cyclicLog ω hω z % (2 * charImgCard F K χ) ≠ 0 :=
    fun h ↦ hz (dvd_trans (dvd_mul_left _ 2) (Nat.dvd_of_mod_eq_zero h))
  have hm1 : TauCeti.cyclicLog ω hω z % (2 * charImgCard F K χ) ≠ charImgCard F K χ :=
    fun h ↦ hz <| Nat.dvd_of_mod_eq_zero <| by
      have hm := Nat.mod_mod_of_dvd (TauCeti.cyclicLog ω hω z)
        (dvd_mul_left (charImgCard F K χ) 2)
      rw [h, Nat.mod_self] at hm
      exact hm.symm
  rw [case4U_def]; simp [hm0, hm1]

/-- `case4U` vanishes at `1`. -/
@[simp]
theorem case4U_one {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω) (χ : Kˣ →* ℂˣ) (k : ℕ) :
    case4U F K ω hω χ k 1 = 0 := by
  have : Finite K := Module.finite_of_finite F
  refine case4U_apply_mod_zero hω χ k ?_
  have h0 : TauCeti.cyclicLog ω hω 1 = 0 := by
    simpa [pow_zero] using TauCeti.cyclicLog_pow ω hω 0
  rw [h0, Nat.zero_mod]

omit [Algebra.IsQuadraticExtension F K] in
private lemma even_charImgCard_of_odd_card_ker (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ}
    (hm_odd : Odd (charKerCard F K χ)) : Even (charImgCard F K χ) := by
  have h2 : Even (Fintype.card F - 1) := by obtain ⟨a, ha⟩ := hodd; exact ⟨a, by omega⟩
  rw [← charImgCard_mul_charKerCard χ, Nat.even_mul] at h2
  exact h2.resolve_right (Nat.not_even_iff_odd.mpr hm_odd)

private lemma dvd_iff_mod_two_mul {a ℓ : ℕ} (hℓ : 0 < ℓ) :
    ℓ ∣ a ↔ a % (2 * ℓ) = 0 ∨ a % (2 * ℓ) = ℓ := by
  constructor
  · rintro ⟨c, rfl⟩
    rcases Nat.even_or_odd' c with ⟨d, rfl | rfl⟩
    · left; rw [show ℓ * (2 * d) = (2 * ℓ) * d by ring, Nat.mul_mod_right]
    · right; rw [show ℓ * (2 * d + 1) = (2 * ℓ) * d + ℓ by ring, Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt (by omega : ℓ < 2 * ℓ)]
  · rintro (h | h)
    · exact dvd_trans (dvd_mul_left ℓ 2) (Nat.dvd_of_mod_eq_zero h)
    · exact Nat.dvd_of_mod_eq_zero <| by
        have hm := Nat.mod_mod_of_dvd a (dvd_mul_left ℓ 2)
        rw [h, Nat.mod_self] at hm
        exact hm.symm

private lemma orderOf_eq_card_sq_sub_one
    {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω) :
    orderOf ω = Fintype.card F ^ 2 - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hω, Nat.card_units, natCard_quadratic_eq_sq F K]

/-- For odd `q` and odd `m`, Frobenius `z ↦ z ^ q` preserves `case4U`. -/
theorem case4U_pow_card (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ}
    (hm_odd : Odd (charKerCard F K χ)) {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (k : ℕ) (z : Kˣ) :
    case4U F K ω hω χ k (z ^ Fintype.card F) = case4U F K ω hω χ k z := by
  have : Finite K := Module.finite_of_finite F
  let ℓ := charImgCard F K χ
  let a := TauCeti.cyclicLog ω hω z
  let b := TauCeti.cyclicLog ω hω (z ^ Fintype.card F)
  have hℓ_pos : 0 < ℓ := charImgCard_pos χ
  have hℓ_even : 2 ∣ ℓ := even_iff_two_dvd.mp (even_charImgCard_of_odd_card_ker hodd hm_odd)
  have hdvd_ord : 2 * ℓ ∣ orderOf ω :=
    (orderOf_eq_card_sq_sub_one (F := F) hω).symm ▸ two_mul_charImgCard_dvd_sq_sub_one hodd χ
  have hb_mod : b % (2 * ℓ) = (Fintype.card F * a) % (2 * ℓ) := by
    have hb_eq : b = (Fintype.card F * a) % orderOf ω := by
      dsimp only [b, a]
      conv_lhs => rw [← TauCeti.pow_cyclicLog ω hω z, ← pow_mul, mul_comm, TauCeti.cyclicLog_pow]
    rw [hb_eq, Nat.mod_mod_of_dvd _ hdvd_ord]
  have hℓ_dvd_qm1 : ℓ ∣ Fintype.card F - 1 := charImgCard_dvd χ
  have hqa : Fintype.card F * a = (Fintype.card F - 1) * a + a := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ Fintype.card_pos)]
  by_cases hℓa : ℓ ∣ a
  · obtain ⟨c, hc⟩ := hℓa
    obtain ⟨t, ht⟩ := hℓ_dvd_qm1
    obtain ⟨ℓ', hℓ'⟩ := hℓ_even
    have h2ℓ_dvd : 2 * ℓ ∣ (Fintype.card F - 1) * a := ⟨ℓ' * t * c, by
      rw [ht, hc, hℓ']; ring⟩
    have hmod_eq : b % (2 * ℓ) = a % (2 * ℓ) := by
      rw [hb_mod, hqa, Nat.add_mod, Nat.mod_eq_zero_of_dvd h2ℓ_dvd, zero_add, Nat.mod_mod]
    rcases (dvd_iff_mod_two_mul hℓ_pos).mp ⟨c, hc⟩ with h0 | h1
    · rw [case4U_apply_mod_zero hω χ k (hmod_eq.trans h0), case4U_apply_mod_zero hω χ k h0]
    · rw [case4U_apply_mod_half hω χ k (hmod_eq.trans h1), case4U_apply_mod_half hω χ k h1]
  · have ha_mod_ℓ : (Fintype.card F * a) % ℓ = a % ℓ := by
      rw [hqa, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hℓ_dvd_qm1, zero_mul,
        Nat.zero_mod, zero_add, Nat.mod_mod]
    have hℓb : ¬ ℓ ∣ b := fun hd ↦ hℓa <| Nat.dvd_of_mod_eq_zero <| by
      rw [← ha_mod_ℓ, ← Nat.mod_mod_of_dvd (Fintype.card F * a) (dvd_mul_left ℓ 2),
        ← hb_mod, Nat.mod_mod_of_dvd _ (dvd_mul_left ℓ 2)]
      exact Nat.mod_eq_zero_of_dvd hd
    rw [case4U_apply_not_dvd hω χ k hℓb, case4U_apply_not_dvd hω χ k hℓa]

/-- For odd `q`, inversion preserves `case4U`. -/
theorem case4U_inv (hodd : Odd (Fintype.card F)) {ω : Kˣ}
    (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω) (χ : Kˣ →* ℂˣ) (k : ℕ) (z : Kˣ) :
    case4U F K ω hω χ k z⁻¹ = case4U F K ω hω χ k z := by
  have : Finite K := Module.finite_of_finite F
  let ℓ := charImgCard F K χ
  let a := TauCeti.cyclicLog ω hω z
  have hℓ_pos : 0 < ℓ := charImgCard_pos χ
  have hdvd_ord : 2 * ℓ ∣ orderOf ω :=
    (orderOf_eq_card_sq_sub_one (F := F) hω).symm ▸ two_mul_charImgCard_dvd_sq_sub_one hodd χ
  rcases eq_or_ne a 0 with ha0 | ha_ne
  · have hz1 : z = 1 := by
      rw [← TauCeti.pow_cyclicLog ω hω z, show TauCeti.cyclicLog ω hω z = 0 from ha0, pow_zero]
    rw [hz1, inv_one]
  · have ha_lt : a < orderOf ω := TauCeti.cyclicLog_lt ω hω z
    have hlog_inv : TauCeti.cyclicLog ω hω z⁻¹ = orderOf ω - a := by
      have hz_inv : z⁻¹ = ω ^ (orderOf ω - a) := (eq_inv_of_mul_eq_one_right (by
        conv_lhs => rw [← TauCeti.pow_cyclicLog ω hω z]
        rw [← pow_add, Nat.add_sub_cancel' ha_lt.le, pow_orderOf_eq_one])).symm
      rw [hz_inv, TauCeti.cyclicLog_pow, Nat.mod_eq_of_lt (by omega)]
    have h0_iff : TauCeti.cyclicLog ω hω z⁻¹ % (2 * ℓ) = 0 ↔ a % (2 * ℓ) = 0 := by
      simpa only [hlog_inv, Nat.dvd_iff_mod_eq_zero] using
        Nat.dvd_sub_iff_right ha_lt.le hdvd_ord
    by_cases h0 : a % (2 * ℓ) = 0
    · rw [case4U_apply_mod_zero hω χ k (h0_iff.mpr h0), case4U_apply_mod_zero hω χ k h0]
    · by_cases h1 : a % (2 * ℓ) = ℓ
      · have h1_inv : TauCeti.cyclicLog ω hω z⁻¹ % (2 * ℓ) = ℓ := by
          let r_inv := TauCeti.cyclicLog ω hω z⁻¹ % (2 * ℓ)
          have hr_lt : r_inv < 2 * ℓ := Nat.mod_lt _ (mul_pos two_pos hℓ_pos)
          have hr_ne0 : r_inv ≠ 0 := mt h0_iff.mp h0
          have hadd : (r_inv + ℓ) % (2 * ℓ) = 0 := by
            have hsum_mod : (TauCeti.cyclicLog ω hω z⁻¹ + a) % (2 * ℓ) = 0 := by
              rw [hlog_inv, Nat.sub_add_cancel ha_lt.le]; exact Nat.mod_eq_zero_of_dvd hdvd_ord
            rwa [show r_inv + ℓ = TauCeti.cyclicLog ω hω z⁻¹ % (2 * ℓ) + a % (2 * ℓ) by
              dsimp only [r_inv]; rw [h1], ← Nat.add_mod]
          rcases Nat.lt_or_ge (r_inv + ℓ) (2 * ℓ) with hlt | hge
          · rw [Nat.mod_eq_of_lt hlt] at hadd; omega
          · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hadd; omega
        rw [case4U_apply_mod_half hω χ k h1_inv, case4U_apply_mod_half hω χ k h1]
      · have hnot_a : ¬ ℓ ∣ a := (dvd_iff_mod_two_mul hℓ_pos).not.mpr (not_or.mpr ⟨h0, h1⟩)
        have hnot_inv : ¬ ℓ ∣ TauCeti.cyclicLog ω hω z⁻¹ := fun hd ↦ hnot_a <| by
          rw [hlog_inv] at hd
          exact (Nat.dvd_sub_iff_right ha_lt.le (dvd_trans (dvd_mul_left ℓ 2) hdvd_ord)).mp hd
        rw [case4U_apply_not_dvd hω χ k hnot_inv, case4U_apply_not_dvd hω χ k hnot_a]

end Case4UDefs

/-! ### 2. Class-Function Weight `case4Weight` (`w(g)`) -/

section Case4WeightHelpers

private lemma dite_true_eq {P : Prop} {α : Sort*} [Decidable P] {t : P → α} {e : ¬ P → α}
    (h : P) : dite P t e = t h := by split_ifs; rfl

private lemma dite_false_eq {P : Prop} {α : Sort*} [Decidable P] {t : P → α} {e : ¬ P → α}
    (h : ¬ P) : dite P t e = e h := by split_ifs; rfl

private lemma isConj_inv {G : Type*} [Group G] {a b : G} (h : IsConj a b) :
    IsConj a⁻¹ b⁻¹ := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨c, by rw [← hc]; group⟩

private lemma isConj_inv_gl2C2 {F : Type*} [Field F] (x : Fˣ) :
    IsConj (gl2C2 x)⁻¹ (gl2C2 x⁻¹) := by
  have hne : -(((x⁻¹ : Fˣ) : F) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 x⁻¹.ne_zero)
  let b := Units.mk0 _ hne
  have hinv : (gl2C2 x)⁻¹ = TauCeti.jordanGL x⁻¹ (b : F) := by
    apply inv_eq_of_mul_eq_one_left; apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, coe_gl2C2,
        TauCeti.coe_jordanGL, sq]
  rw [hinv, gl2C2_def]
  exact TauCeti.isConj_jordanGL x⁻¹ b

private lemma pow_card_pow_card_units {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] (z : Kˣ) :
    (z ^ Fintype.card F) ^ Fintype.card F = z := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← Nat.card_eq_fintype_card (α := F)]
  exact TauCeti.FiniteField.pow_natCard_pow_natCard (K := F) (z : K)

end Case4WeightHelpers

section Case4WeightDefs

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

private noncomputable def case4WeightAux (ω : Kˣ) (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (ε : Fˣ) {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    (χ : Kˣ →* ℂˣ) (k : ℕ) (C : ConjClasses (GL (Fin 2) F)) : ℝ := by
  classical
  let m : ℝ := charKerCard F K χ
  let q : ℝ := Fintype.card F
  exact
    if h1 : ∃ x : Fˣ, C = ConjClasses.mk (gl2C1 x) then
      let x := h1.choose
      ((q + 1) / (2 * m * q)) * propInd ℝ (χ (Units.map (algebraMap F K : F →* K) x) ≠ 1) -
        ((q - 1) / 2) * case4U F K ω hω χ k (Units.map (algebraMap F K : F →* K) x)
    else if h2 : ∃ x : Fˣ, C = ConjClasses.mk (gl2C2 x) then
      let x := h2.choose
      (1 / (2 * m * q)) * propInd ℝ (χ (Units.map (algebraMap F K : F →* K) x) ≠ 1) +
        (1 / 2) * case4U F K ω hω χ k (Units.map (algebraMap F K : F →* K) x)
    else if h3 : ∃ p : Fˣ × Fˣ, p.1 ≠ p.2 ∧ C = ConjClasses.mk (gl2C3 p.1 p.2) then
      let p := h3.choose
      (1 / ((k : ℝ) * m * q)) * ((diffPairSet ε k (p.1 / p.2)).card : ℝ)
    else if h4 : ∃ z : Kˣ, (z : K) ∉ Set.range (algebraMap F K) ∧
        C = ConjClasses.mk (gl2C4 r hr_sq hns z) then
      let z := h4.choose
      (case4U F K ω hω χ k z + case4U F K ω hω χ k (z ^ Fintype.card F)) / 2
    else 0

/-- Conjugation-invariant weight `w : GL₂(F) → ℝ` for Case 4 (`Section \ref{case4}`). -/
noncomputable def case4Weight (ω : Kˣ) (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (ε : Fˣ) {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    (χ : Kˣ →* ℂˣ) (k : ℕ) (g : GL (Fin 2) F) : ℝ :=
  case4WeightAux ω hω ε hr_sq hns χ k (ConjClasses.mk g)

/-- `case4Weight` is invariant under conjugacy (`IsConj g h`). -/
theorem case4Weight_isConj (ω : Kˣ) (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (ε : Fˣ) {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    (χ : Kˣ →* ℂˣ) (k : ℕ) {g h : GL (Fin 2) F} (hconj : IsConj g h) :
    case4Weight ω hω ε hr_sq hns χ k g = case4Weight ω hω ε hr_sq hns χ k h := by
  rw [case4Weight, case4Weight, ConjClasses.mk_eq_mk_iff_isConj.mpr hconj]

/-- `case4Weight` is conjugation-invariant (`w (h * g * h⁻¹) = w g`). -/
theorem case4Weight_conj (ω : Kˣ) (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (ε : Fˣ) {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    (χ : Kˣ →* ℂˣ) (k : ℕ) (g h : GL (Fin 2) F) :
    case4Weight ω hω ε hr_sq hns χ k (h * g * h⁻¹) =
      case4Weight ω hω ε hr_sq hns χ k g :=
  case4Weight_isConj ω hω ε hr_sq hns χ k (isConj_iff.mpr ⟨h, rfl⟩).symm

/-- Evaluation of `case4Weight` at `c₁(x)`. -/
theorem case4Weight_gl2C1 (ω : Kˣ) (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (ε : Fˣ) {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    (χ : Kˣ →* ℂˣ) (k : ℕ) (x : Fˣ) :
    case4Weight ω hω ε hr_sq hns χ k (gl2C1 x) =
      (((Fintype.card F : ℝ) + 1) / (2 * (charKerCard F K χ : ℝ) * (Fintype.card F : ℝ))) *
          propInd ℝ (χ (Units.map (algebraMap F K : F →* K) x) ≠ 1) -
        (((Fintype.card F : ℝ) - 1) / 2) *
          case4U F K ω hω χ k (Units.map (algebraMap F K : F →* K) x) := by
  classical
  have h1 : ∃ x' : Fˣ, ConjClasses.mk (gl2C1 x) = ConjClasses.mk (gl2C1 x') := ⟨x, rfl⟩
  have hx : h1.choose = x := by
    have hc := ConjClasses.mk_eq_mk_iff_isConj.mp h1.choose_spec
    have hfn : ∀ y : Fˣ, IsConj (gl2C1 x) (gl2C1 y) → y = x := fun y hy ↦ by
      rw [gl2C1_def, gl2C1_def, TauCeti.isConj_scalar_iff] at hy
      exact hy.symm
    exact hfn h1.choose hc
  rw [case4Weight, case4WeightAux]; dsimp only; rw [dite_true_eq h1, hx]

/-- Evaluation of `case4Weight` at `c₂(x)`. -/
theorem case4Weight_gl2C2 (ω : Kˣ) (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (ε : Fˣ) {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    (χ : Kˣ →* ℂˣ) (k : ℕ) (x : Fˣ) :
    case4Weight ω hω ε hr_sq hns χ k (gl2C2 x) =
      (1 / (2 * (charKerCard F K χ : ℝ) * (Fintype.card F : ℝ))) *
          propInd ℝ (χ (Units.map (algebraMap F K : F →* K) x) ≠ 1) +
        (1 / 2) * case4U F K ω hω χ k (Units.map (algebraMap F K : F →* K) x) := by
  classical
  have hn1 : ¬ ∃ x' : Fˣ, ConjClasses.mk (gl2C2 x) = ConjClasses.mk (gl2C1 x') := by
    rintro ⟨x', h⟩
    have hc := ConjClasses.mk_eq_mk_iff_isConj.mp h; rw [gl2C2_def, gl2C1_def] at hc
    exact TauCeti.not_isConj_scalar_jordanGL_one x' x hc.symm
  have h2 : ∃ x' : Fˣ, ConjClasses.mk (gl2C2 x) = ConjClasses.mk (gl2C2 x') := ⟨x, rfl⟩
  have hx : h2.choose = x := by
    have hc := ConjClasses.mk_eq_mk_iff_isConj.mp h2.choose_spec
    have hfn : ∀ y : Fˣ, IsConj (gl2C2 x) (gl2C2 y) → y = x := fun y hy ↦ by
      rw [gl2C2_def, gl2C2_def, TauCeti.isConj_jordanGL_one_iff] at hy
      exact hy.symm
    exact hfn h2.choose hc
  rw [case4Weight, case4WeightAux]; dsimp only; rw [dite_false_eq hn1, dite_true_eq h2, hx]

/-- Evaluation of `case4Weight` at `c₃(x, y)` (`x ≠ y`). -/
theorem case4Weight_gl2C3 (ω : Kˣ) (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (ε : Fˣ) {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    (χ : Kˣ →* ℂˣ) (k : ℕ) {x y : Fˣ} (hxy : x ≠ y) :
    case4Weight ω hω ε hr_sq hns χ k (gl2C3 x y) =
      (1 / ((k : ℝ) * (charKerCard F K χ : ℝ) * (Fintype.card F : ℝ))) *
        ((diffPairSet ε k (x / y)).card : ℝ) := by
  classical
  have hn1 : ¬ ∃ x' : Fˣ, ConjClasses.mk (gl2C3 x y) = ConjClasses.mk (gl2C1 x') := by
    rintro ⟨x', h⟩
    have hc := ConjClasses.mk_eq_mk_iff_isConj.mp h; rw [gl2C3_def, gl2C1_def] at hc
    exact TauCeti.not_isConj_scalar_diagGL x' hxy hc.symm
  have hn2 : ¬ ∃ x' : Fˣ, ConjClasses.mk (gl2C3 x y) = ConjClasses.mk (gl2C2 x') := by
    rintro ⟨x', h⟩
    have hc := ConjClasses.mk_eq_mk_iff_isConj.mp h; rw [gl2C3_def, gl2C2_def] at hc
    exact TauCeti.not_isConj_diagGL_jordanGL_one x y x' hc
  have h3 : ∃ p : Fˣ × Fˣ, p.1 ≠ p.2 ∧
      ConjClasses.mk (gl2C3 x y) = ConjClasses.mk (gl2C3 p.1 p.2) := ⟨(x, y), hxy, rfl⟩
  have hcard : (diffPairSet ε k (h3.choose.1 / h3.choose.2)).card =
      (diffPairSet ε k (x / y)).card := by
    have hab := ConjClasses.mk_eq_mk_iff_isConj.mp h3.choose_spec.2
    have hfn : ∀ p : Fˣ × Fˣ, IsConj (gl2C3 x y) (gl2C3 p.1 p.2) →
        (diffPairSet ε k (p.1 / p.2)).card = (diffPairSet ε k (x / y)).card := fun p hp ↦ by
      rw [gl2C3_def, gl2C3_def, TauCeti.isConj_diagGL_iff] at hp
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]
      · rw [← h1, ← h2, ← inv_div x y, card_diffPairSet_inv]
    exact hfn h3.choose hab
  rw [case4Weight, case4WeightAux]; dsimp only
  rw [dite_false_eq hn1, dite_false_eq hn2, dite_true_eq h3, hcard]

private lemma case4Weight_gl2C4_raw (ω : Kˣ) (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (ε : Fˣ) {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    (χ : Kˣ →* ℂˣ) (k : ℕ) {z : Kˣ} (hz : (z : K) ∉ Set.range (algebraMap F K)) :
    case4Weight ω hω ε hr_sq hns χ k (gl2C4 r hr_sq hns z) =
      (case4U F K ω hω χ k z + case4U F K ω hω χ k (z ^ Fintype.card F)) / 2 := by
  classical
  have hc4_T := isConj_gl2C4_gl2NonSplitTorusHom hr_sq hns hz
  have hn1 : ¬ ∃ x' : Fˣ, ConjClasses.mk (gl2C4 r hr_sq hns z) = ConjClasses.mk (gl2C1 x') := by
    rintro ⟨x', h⟩
    have hc := ConjClasses.mk_eq_mk_iff_isConj.mp h; rw [gl2C1_def] at hc
    exact TauCeti.not_isConj_scalar_gl2NonSplitTorusHom x' hz (hc.symm.trans hc4_T)
  have hn2 : ¬ ∃ x' : Fˣ, ConjClasses.mk (gl2C4 r hr_sq hns z) = ConjClasses.mk (gl2C2 x') := by
    rintro ⟨x', h⟩
    have hc := ConjClasses.mk_eq_mk_iff_isConj.mp h; rw [gl2C2_def] at hc
    exact TauCeti.not_isConj_jordanGL_one_gl2NonSplitTorusHom x' z (hc.symm.trans hc4_T)
  have hn3 : ¬ ∃ p : Fˣ × Fˣ, p.1 ≠ p.2 ∧
      ConjClasses.mk (gl2C4 r hr_sq hns z) = ConjClasses.mk (gl2C3 p.1 p.2) := by
    rintro ⟨⟨a, b⟩, _, h⟩
    have hc := ConjClasses.mk_eq_mk_iff_isConj.mp h; rw [gl2C3_def] at hc
    exact TauCeti.not_isConj_diagGL_gl2NonSplitTorusHom a b hz (hc.symm.trans hc4_T)
  have h4 : ∃ z' : Kˣ, (z' : K) ∉ Set.range (algebraMap F K) ∧
      ConjClasses.mk (gl2C4 r hr_sq hns z) = ConjClasses.mk (gl2C4 r hr_sq hns z') :=
    ⟨z, hz, rfl⟩
  have hconj := (isConj_gl2C4_iff hr_sq hns hz).mp
    (ConjClasses.mk_eq_mk_iff_isConj.mp h4.choose_spec.2)
  rw [case4Weight, case4WeightAux]; dsimp only
  rw [dite_false_eq hn1, dite_false_eq hn2, dite_false_eq hn3, dite_true_eq h4]
  rcases hconj with h_eq | h_eq
  · rw [h_eq]
  · rw [h_eq, pow_card_pow_card_units z, add_comm]

/-- Evaluation of `case4Weight` at `c₄(z)` (`z ∉ F`) for odd `q` and odd `m`. -/
theorem case4Weight_gl2C4 (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ}
    (hm_odd : Odd (charKerCard F K χ)) (ω : Kˣ) (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (ε : Fˣ) {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    (k : ℕ) {z : Kˣ} (hz : (z : K) ∉ Set.range (algebraMap F K)) :
    case4Weight ω hω ε hr_sq hns χ k (gl2C4 r hr_sq hns z) = case4U F K ω hω χ k z := by
  rw [case4Weight_gl2C4_raw ω hω ε hr_sq hns χ k hz, case4U_pow_card hodd hm_odd hω k z]
  ring

/-- `case4Weight` vanishes at `1`. -/
@[simp]
theorem case4Weight_one (ω : Kˣ) (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (ε : Fˣ) {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    (χ : Kˣ →* ℂˣ) (k : ℕ) :
    case4Weight ω hω ε hr_sq hns χ k 1 = 0 := by
  rw [show (1 : GL (Fin 2) F) = gl2C1 1 by rw [gl2C1_def, map_one], case4Weight_gl2C1,
    map_one, map_one, propInd_of_false _ (not_not.mpr rfl), case4U_one]
  ring

/-- For odd `q`, `case4Weight` is a symmetric group weight (`w g⁻¹ = w g`). -/
theorem isSymmGroupWeight_case4Weight (hodd : Odd (Fintype.card F))
    (ω : Kˣ) (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (ε : Fˣ) {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    (χ : Kˣ →* ℂˣ) (k : ℕ) :
    IsSymmGroupWeight (case4Weight ω hω ε hr_sq hns χ k) := by
  rw [isSymmGroupWeight_iff]
  intro g
  have hinv_ne : ∀ u : ℂˣ, u⁻¹ ≠ 1 ↔ u ≠ 1 := fun u ↦ by rw [ne_eq, ne_eq, inv_eq_one]
  rcases exists_isConj_gl2ClassRep hr_sq hns g with
      ⟨x, rfl⟩ | ⟨x, hc⟩ | ⟨x, y, hxy, hc⟩ | ⟨z, hz, hc⟩
  · have hinv : (gl2C1 x)⁻¹ = gl2C1 x⁻¹ := by rw [gl2C1_def, gl2C1_def, map_inv]
    rw [hinv, case4Weight_gl2C1, case4Weight_gl2C1, map_inv, map_inv, propInd_iff (hinv_ne _),
      case4U_inv hodd hω]
  · rw [case4Weight_isConj _ _ _ _ _ _ _ (isConj_inv hc),
      case4Weight_isConj _ _ _ _ _ _ _ hc,
      case4Weight_isConj _ _ _ _ _ _ _ (isConj_inv_gl2C2 x),
      case4Weight_gl2C2, case4Weight_gl2C2, map_inv, map_inv, propInd_iff (hinv_ne _),
      case4U_inv hodd hω]
  · have hinv : (gl2C3 x y)⁻¹ = gl2C3 x⁻¹ y⁻¹ := by
      apply inv_eq_of_mul_eq_one_left; apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, coe_gl2C3]
    rw [case4Weight_isConj _ _ _ _ _ _ _ (isConj_inv hc), case4Weight_isConj _ _ _ _ _ _ _ hc,
      hinv, case4Weight_gl2C3 _ _ _ _ _ _ _ (inv_inj.ne.mpr hxy),
      case4Weight_gl2C3 _ _ _ _ _ _ _ hxy,
      show x⁻¹ / y⁻¹ = (x / y)⁻¹ by simp [div_eq_mul_inv, mul_comm], card_diffPairSet_inv]
  · have hz_inv : ((z⁻¹ : Kˣ) : K) ∉ Set.range (algebraMap F K) := by
      rintro ⟨a, ha⟩; exact hz ⟨a⁻¹, by rw [map_inv₀, ha, Units.val_inv_eq_inv_val, inv_inv]⟩
    rw [case4Weight_isConj _ _ _ _ _ _ _ (isConj_inv hc), case4Weight_isConj _ _ _ _ _ _ _ hc,
      (map_inv _ z).symm, case4Weight_gl2C4_raw _ _ _ _ _ _ _ hz_inv,
      case4Weight_gl2C4_raw _ _ _ _ _ _ _ hz, inv_pow, case4U_inv hodd hω, case4U_inv hodd hω]

end Case4WeightDefs

/-! ### 3. Adjacency Lemma (`case4Weight_eq_zero_of_le_eta`) -/

section Case4Adjacency

variable {F K V : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Adjacency of `case4Weight` for `derangementCayley ρ t`: if `t ≤ eta ρ g`, then
`case4Weight ... (minDvdThreshold q t) g = 0` (`Section \ref{case4}`). -/
theorem case4Weight_eq_zero_of_le_eta (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ}
    (hℓ_even : Even (charImgCard F K χ)) {t : ℕ} (ht1 : 1 ≤ t)
    {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    (hωε : Units.map (algebraMap F K : F →* K) ε = ω ^ (Fintype.card F + 1))
    {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1)
    {g : GL (Fin 2) F} (hη : t ≤ eta ρ g) :
    case4Weight ω hω ε hr_sq hns χ (minDvdThreshold (Fintype.card F) t) g = 0 := by
  have : Finite K := Module.finite_of_finite F
  let k := minDvdThreshold (Fintype.card F) t
  have h2q1 : 2 ∣ Fintype.card F + 1 := by obtain ⟨a, ha⟩ := hodd; exact ⟨a + 1, by omega⟩
  have hlog_unit : ∀ x : Fˣ, χ (Units.map (algebraMap F K : F →* K) x) = 1 →
      case4U F K ω hω χ k (Units.map (algebraMap F K : F →* K) x) = 0 := by
    intro x hx
    have hpow_eq : Units.map (algebraMap F K : F →* K) x =
        ω ^ ((Fintype.card F + 1) * TauCeti.cyclicLog ε hε x) := by
      conv_lhs => rw [← TauCeti.pow_cyclicLog ε hε x]
      rw [map_pow, hωε, ← pow_mul]
    have hdvd_ord : 2 * charImgCard F K χ ∣ orderOf ω :=
      (orderOf_eq_card_sq_sub_one (F := F) hω).symm ▸ two_mul_charImgCard_dvd_sq_sub_one hodd χ
    have hdvd_log : 2 * charImgCard F K χ ∣
        TauCeti.cyclicLog ω hω (Units.map (algebraMap F K : F →* K) x) := by
      rw [hpow_eq, TauCeti.cyclicLog_pow]
      exact (Nat.dvd_mod_iff hdvd_ord).mpr
        (mul_dvd_mul h2q1 ((mem_ker_iff_dvd_cyclicLog χ hε x).mp hx))
    exact case4U_apply_mod_zero hω χ k (Nat.mod_eq_zero_of_dvd hdvd_log)
  rcases exists_isConj_gl2ClassRep hr_sq hns g with
      ⟨x, rfl⟩ | ⟨x, hc⟩ | ⟨x, y, hxy, hc⟩ | ⟨z, hz, hc⟩
  · have hx : χ (Units.map (algebraMap F K : F →* K) x) = 1 := by_contra fun hne ↦ by
      have hη1 := hη
      rw [eta_of_isConj_gl2C1 hchar (IsConj.refl _), propInd_of_false _ hne, mul_zero] at hη1
      omega
    rw [case4Weight_gl2C1, propInd_of_false _ (not_not.mpr hx), hlog_unit x hx]; ring
  · have hx : χ (Units.map (algebraMap F K : F →* K) x) = 1 := by_contra fun hne ↦ by
      have hη2 := hη
      rw [eta_of_isConj_gl2C2 hψ hchar hc, propInd_of_false _ hne, mul_zero] at hη2
      omega
    rw [case4Weight_isConj _ _ _ _ _ _ _ hc, case4Weight_gl2C2,
      propInd_of_false _ (not_not.mpr hx), hlog_unit x hx]; ring
  · rw [case4Weight_isConj _ _ _ _ _ _ _ hc, case4Weight_gl2C3 _ _ _ _ _ _ _ hxy]
    by_cases hcard0 : (diffPairSet ε k (x / y)).card = 0
    · rw [hcard0, Nat.cast_zero, mul_zero]
    · exfalso
      obtain ⟨⟨i, j⟩, hij_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard0)
      rw [mem_diffPairSet_iff] at hij_mem
      let d_abs : ℕ := Int.natAbs ((i : ℤ) - j)
      have hd_pos : 0 < d_abs := by
        have hij_ne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij_mem.1 (Fin.ext h)
        dsimp only [d_abs]; omega
      have hd_lt_k : d_abs < k := by have := i.isLt; have := j.isLt; dsimp only [d_abs]; omega
      let d' := Nat.gcd d_abs (Fintype.card F - 1)
      have hd'_dvd : d' ∣ Fintype.card F - 1 := Nat.gcd_dvd_right _ _
      have hd'_lt_t : d' < t :=
        lt_of_dvd_of_lt_minDvdThreshold hd'_dvd
          (lt_of_le_of_lt (Nat.gcd_le_left _ hd_pos) hd_lt_k)
      have hord_ε : orderOf ε = Fintype.card F - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hε, Nat.card_units, Nat.card_eq_fintype_card]
      have hord_xy : orderOf (x / y) = (Fintype.card F - 1) / d' := by
        have hxy_zpow : x / y = ε ^ ((i : ℤ) - j) := hij_mem.2.symm
        rcases le_or_gt (j : ℕ) i with hij_le | hij_gt
        · rw [hxy_zpow, show ((i : ℤ) - j) = d_abs by dsimp only [d_abs]; omega,
            zpow_natCast, orderOf_pow' _ hd_pos.ne', hord_ε, Nat.gcd_comm]
        · rw [hxy_zpow, show ((i : ℤ) - j) = -(d_abs : ℤ) by dsimp only [d_abs]; omega,
            _root_.zpow_neg, zpow_natCast, orderOf_inv, orderOf_pow' _ hd_pos.ne',
            hord_ε, Nat.gcd_comm]
      have hqm1_pos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
      have hdiv_eq : (Fintype.card F - 1) / orderOf (x / y) = d' := by
        rw [hord_xy]
        exact Nat.div_eq_of_eq_mul_right (Nat.div_pos (Nat.le_of_dvd hqm1_pos hd'_dvd)
          (Nat.gcd_pos_of_pos_right _ hqm1_pos)) (Nat.div_mul_cancel hd'_dvd).symm
      have hle_prod : eta ρ g ≤ d' := by
        rw [eta_of_isConj_gl2C3 hchar hxy hc, hdiv_eq]
        by_cases h : χ (Units.map (algebraMap F K : F →* K) y) ^ orderOf (x / y) = 1 <;>
          simp [propInd_of_true, propInd_of_false, h]
      omega
  · have hη4 := eta_of_isConj_gl2C4 hr_sq hns hchar hz hc
    have hze : χ z ^ cosetOrder F K z = 1 := by_contra fun hne ↦ by
      rw [propInd_of_false _ hne, mul_zero, zero_sub] at hη4
      have hp : 0 ≤ propInd ℤ (χ z = 1) := by by_cases h : χ z = 1 <;> simp [h]
      omega
    have hzq_e : χ (z ^ Fintype.card F) ^ cosetOrder F K (z ^ Fintype.card F) = 1 := by
      rw [cosetOrder_pow_card, map_pow, ← pow_mul, mul_comm (Fintype.card F), pow_mul,
        hze, one_pow]
    have h2ℓ := even_iff_two_dvd.mp hℓ_even
    rw [case4Weight_isConj _ _ _ _ _ _ _ hc, case4Weight_gl2C4_raw _ _ _ _ _ _ _ hz,
      case4U_apply_mod_zero hω χ k (Nat.mod_eq_zero_of_dvd
        (two_mul_dvd_cyclicLog_of_pow_cosetOrder_eq_one hodd h2ℓ hω hε hωε hze)),
      case4U_apply_mod_zero hω χ k (Nat.mod_eq_zero_of_dvd
        (two_mul_dvd_cyclicLog_of_pow_cosetOrder_eq_one hodd h2ℓ hω hε hωε hzq_e)),
      add_zero, zero_div]

end Case4Adjacency

/-! ### 4. Torus Sums (`EKR06.tex:466`) -/

section Case4TorusSums

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

omit [Algebra.IsQuadraticExtension F K] in
private lemma charImgCard_mul_charKerCard_cast (χ : Kˣ →* ℂˣ) :
    (charImgCard F K χ : ℂ) * (charKerCard F K χ : ℂ) = (Fintype.card F : ℂ) - 1 := by
  have h : ((charImgCard F K χ * charKerCard F K χ : ℕ) : ℂ) =
      ((Fintype.card F - 1 : ℕ) : ℂ) := by
    exact_mod_cast charImgCard_mul_charKerCard χ
  rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h
  push_cast at h; exact h

omit [Algebra.IsQuadraticExtension F K] in
private lemma half_charKerCard_mul_card_add_one (hodd : Odd (Fintype.card F)) (χ : Kˣ →* ℂˣ) :
    ((charKerCard F K χ * (Fintype.card F + 1) / 2 : ℕ) : ℂ) =
      (charKerCard F K χ : ℂ) * ((Fintype.card F : ℂ) + 1) / 2 := by
  have h2_q1 : 2 ∣ charKerCard F K χ * (Fintype.card F + 1) := by
    obtain ⟨a, ha⟩ := hodd; exact dvd_mul_of_dvd_right ⟨a + 1, by omega⟩ _
  have h : ((2 * (charKerCard F K χ * (Fintype.card F + 1) / 2) : ℕ) : ℂ) =
      ((charKerCard F K χ * (Fintype.card F + 1) : ℕ) : ℂ) := by
    exact_mod_cast Nat.mul_div_cancel' h2_q1
  push_cast at h; linear_combination h / 2

private lemma mul_case4U_split_ite [Finite K] {ω : Kˣ}
    (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω) (χ : Kˣ →* ℂˣ) (k : ℕ) (c : ℂ) (z : Kˣ) :
    c * (case4U F K ω hω χ k z : ℂ) =
      (if TauCeti.cyclicLog ω hω z % (2 * charImgCard F K χ) = charImgCard F K χ then
          c * (case4U F K ω hω χ k z : ℂ) else 0) +
        (if ¬ charImgCard F K χ ∣ TauCeti.cyclicLog ω hω z then
          c * (case4U F K ω hω χ k z : ℂ) else 0) := by
  have hℓ_pos : 0 < charImgCard F K χ := charImgCard_pos χ
  by_cases hℓa : charImgCard F K χ ∣ TauCeti.cyclicLog ω hω z
  · rcases (dvd_iff_mod_two_mul hℓ_pos).mp hℓa with h0 | h1
    · have hne : TauCeti.cyclicLog ω hω z % (2 * charImgCard F K χ) ≠ charImgCard F K χ := by
        rw [h0]; exact hℓ_pos.ne'.symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        ite_eq_right_iff.mpr (fun h ↦ absurd hℓa h),
        case4U_apply_mod_zero hω χ k h0, Complex.ofReal_zero, mul_zero, add_zero]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd hℓa h), add_zero]
  · have hne : TauCeti.cyclicLog ω hω z % (2 * charImgCard F K χ) ≠ charImgCard F K χ :=
      fun h ↦ hℓa ((dvd_iff_mod_two_mul hℓ_pos).mpr (Or.inr h))
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_left_iff.mpr (fun h ↦ absurd hℓa h), zero_add]

private lemma sum_mul_case4U_split [Fintype K] [DecidableEq K]
    {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω) (χ : Kˣ →* ℂˣ) (k : ℕ) (φ : Kˣ → ℂ) :
    (∑ z : Kˣ, φ z * (case4U F K ω hω χ k z : ℂ)) =
      (2 / ((charKerCard F K χ : ℂ) * Fintype.card F)) *
          ((k : ℂ) / ((Fintype.card F : ℂ) - 1) + 1 / ((Fintype.card F : ℂ) + 1)) *
        (∑ z ∈ Finset.univ.filter
          (fun z : Kˣ ↦ TauCeti.cyclicLog ω hω z % (2 * charImgCard F K χ) = charImgCard F K χ),
          φ z) +
      ((k : ℂ) / ((charKerCard F K χ : ℂ) * Fintype.card F * ((Fintype.card F : ℂ) - 1))) *
        (∑ z ∈ Finset.univ.filter
          (fun z : Kˣ ↦ ¬ charImgCard F K χ ∣ TauCeti.cyclicLog ω hω z), φ z) := by
  rw [Finset.sum_congr rfl (fun z _ ↦ mul_case4U_split_ite hω χ k (φ z) z),
    Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [case4U_apply_mod_half hω χ k (Finset.mem_filter.mp hz).2]; push_cast; ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [case4U_apply_not_dvd hω χ k (Finset.mem_filter.mp hz).2]; push_cast; ring

/-- Torus norm-character sum against `case4U` (`EKR06.tex:466`). -/
theorem sum_norm_mul_case4U [Fintype K] [DecidableEq K]
    (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ}
    (hm_odd : Odd (charKerCard F K χ))
    {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    (hωε : Units.map (algebraMap F K : F →* K) ε = ω ^ (Fintype.card F + 1))
    (k : ℕ) (α : Fˣ →* ℂˣ) :
    ∑ z : Kˣ, (α (TauCeti.Algebra.normUnits F z) : ℂ) * (case4U F K ω hω χ k z : ℂ) =
      ((k : ℂ) * ((Fintype.card F : ℂ) + 1) /
          ((charKerCard F K χ : ℂ) * (Fintype.card F : ℂ))) * propInd ℂ (α = 1) +
        (1 / (Fintype.card F : ℂ)) * propInd ℂ (α ^ charImgCard F K χ = 1) := by
  rw [sum_mul_case4U_split hω χ k _, sum_log_eq_mod_two_mul hodd hm_odd hω hε hωε α,
    sum_log_not_dvd χ hω hε hωε α, half_charKerCard_mul_card_add_one hodd χ]
  have hm_ne : (charKerCard F K χ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (charKerCard_pos χ).ne'
  have hq_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hq1_ne : (Fintype.card F : ℂ) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card F)
  have hqm1_ne : (Fintype.card F : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (Fintype.one_lt_card (α := F)).ne')
  have hq_eq : (Fintype.card F : ℂ) = (charImgCard F K χ : ℂ) * (charKerCard F K χ : ℂ) + 1 :=
    eq_add_of_sub_eq (charImgCard_mul_charKerCard_cast (K := K) χ).symm
  field_simp [hm_ne, hq_ne, hq1_ne, hqm1_ne]
  rw [hq_eq]; ring

/-- Torus cuspidal-character sum against `case4U` (`EKR06.tex:466`). -/
theorem sum_cuspidal_mul_case4U [Fintype K] [DecidableEq K]
    (hodd : Odd (Fintype.card F)) (χ : Kˣ →* ℂˣ)
    {lam : Kˣ →* ℂˣ} (hlam : lam.comp (powMonoidHom (Fintype.card F)) ≠ lam)
    {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω) (k : ℕ) :
    ∑ z : Kˣ, (lam z : ℂ) * (case4U F K ω hω χ k z : ℂ) =
      (-1 / (Fintype.card F : ℂ)) *
          (1 + (k : ℂ) * ((Fintype.card F : ℂ) + 1) / ((Fintype.card F : ℂ) - 1)) *
        propInd ℂ (lam ^ (2 * charImgCard F K χ) = 1) := by
  rw [sum_mul_case4U_split hω χ k _, sum_cuspidal_log_eq_mod_two_mul hodd χ hlam hω,
    sum_cuspidal_log_not_dvd χ hlam hω, half_charKerCard_mul_card_add_one hodd χ]
  have hm_ne : (charKerCard F K χ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (charKerCard_pos χ).ne'
  have hq_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hq1_ne : (Fintype.card F : ℂ) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card F)
  have hqm1_ne : (Fintype.card F : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (Fintype.one_lt_card (α := F)).ne')
  field_simp [hm_ne, hq_ne, hq1_ne, hqm1_ne]; ring

end Case4TorusSums

/-! ### 5. Eigenvalues of `case4Weight` (`Proposition \ref{last}`) -/

section Case4EigenvaluesHelpers

private lemma fdrep_char_eq_of_isConj {G : Type*} [Group G] (ρ : FDRep ℂ G) {g h : G}
    (hc : IsConj g h) : ρ.character g = ρ.character h := by
  have h1 := TauCeti.ClassFunction.eq_of_isConj (TauCeti.ClassFunction.ofFDRep ρ) hc
  simpa only [TauCeti.ClassFunction.ofFDRep_apply] using h1

private lemma hom_pow_mul {G H : Type*} [MulOneClass G] [CommMonoid H]
    (α : G →* H) (m n : ℕ) : α ^ (m * n) = (α ^ m) ^ n :=
  MonoidHom.ext fun x ↦ by simp only [MonoidHom.pow_apply, pow_mul]

private lemma hom_one_pow {G H : Type*} [MulOneClass G] [CommMonoid H] (n : ℕ) :
    (1 : G →* H) ^ n = 1 :=
  MonoidHom.ext fun _ ↦ by simp only [MonoidHom.one_apply, one_pow]

private lemma sum_filter_subgroup_units {G : Type*} [CommGroup G] [Fintype G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (α : G →* ℂˣ) :
    ∑ x ∈ Finset.univ.filter (· ∈ H), (α x : ℂ) =
      (Nat.card H : ℂ) * propInd ℂ (∀ x ∈ H, α x = 1) := by
  by_cases hall : ∀ x ∈ H, α x = 1
  · rw [propInd_of_true _ hall, mul_one, Finset.sum_congr rfl (fun x hx ↦ by
        rw [hall x (Finset.mem_filter.mp hx).2, Units.val_one]),
      Finset.sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
  · rw [propInd_of_false _ hall, mul_zero]
    push Not at hall
    obtain ⟨h₀, hh₀_mem, hh₀_ne⟩ := hall
    let S_sum := ∑ x ∈ Finset.univ.filter (· ∈ H), (α x : ℂ)
    have hmul : (α h₀ : ℂ) * S_sum = S_sum := by
      dsimp only [S_sum]; rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ ↦ h₀ * x)
        (fun x hx ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, H.mul_mem hh₀_mem (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun y hy ↦ ⟨h₀⁻¹ * y, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, H.mul_mem (H.inv_mem hh₀_mem) (Finset.mem_filter.mp hy).2⟩,
          by group⟩)
        (fun x _ ↦ by rw [map_mul, Units.val_mul])
    exact (mul_eq_zero.mp (show ((α h₀ : ℂ) - 1) * S_sum = 0 by
      rw [sub_mul, one_mul, hmul, sub_self])).resolve_left
      (sub_ne_zero.mpr fun heq ↦ hh₀_ne (Units.ext heq))

private lemma ker_units_eq_pow_range {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    (χ : Kˣ →* ℂˣ) :
    (χ.comp (Units.map (algebraMap F K : F →* K))).ker =
      (powMonoidHom (charImgCard F K χ) : Fˣ →* Fˣ).range := by
  let _ := Fintype.ofFinite F
  refine (Subgroup.eq_of_le_of_card_ge ?_ ?_).symm
  · rintro _ ⟨x, rfl⟩
    rw [powMonoidHom_apply, MonoidHom.mem_ker, MonoidHom.comp_apply, map_pow, map_pow]
    exact pow_charImgCard_eq_one χ x
  · have hcard_r :
        Nat.card (powMonoidHom (charImgCard F K χ) : Fˣ →* Fˣ).range = charKerCard F K χ := by
      rw [IsCyclic.card_powMonoidHom_range, Nat.card_units, Nat.card_eq_fintype_card,
        Nat.gcd_eq_right (charImgCard_dvd χ), charKerCard_eq_div]
    rw [hcard_r, charKerCard_def]

private lemma sum_mul_propInd_ker_ne_one {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] (χ : Kˣ →* ℂˣ) (β : Fˣ →* ℂˣ) :
    ∑ x : Fˣ, (β x : ℂ) * propInd ℂ (χ (Units.map (algebraMap F K : F →* K) x) ≠ 1) =
      ((Fintype.card F : ℂ) - 1) * propInd ℂ (β = 1) -
        (charKerCard F K χ : ℂ) * propInd ℂ (β ^ charImgCard F K χ = 1) := by
  classical
  let ψ := χ.comp (Units.map (algebraMap F K : F →* K))
  have hterm : ∑ x : Fˣ, (β x : ℂ) * propInd ℂ (ψ x ≠ 1) =
      ∑ x ∈ Finset.univ.filter (fun x : Fˣ ↦ x ∉ ψ.ker), (β x : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : ψ x = 1
    · have hk : x ∈ ψ.ker := MonoidHom.mem_ker.mpr h
      rw [propInd_of_false _ (not_not.mpr h), mul_zero,
        ite_eq_right_iff.mpr (fun hc ↦ absurd hk hc)]
    · have hk : x ∉ ψ.ker := mt MonoidHom.mem_ker.mp h
      rw [propInd_of_true _ h, mul_one, ite_eq_left_iff.mpr (fun hc ↦ absurd hk hc)]
  have hsplit : ∑ x ∈ Finset.univ.filter (fun x : Fˣ ↦ x ∉ ψ.ker), (β x : ℂ) =
      (∑ x : Fˣ, (β x : ℂ)) - ∑ x ∈ Finset.univ.filter (· ∈ ψ.ker), (β x : ℂ) :=
    eq_sub_of_add_eq'
      (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ ψ.ker) (fun x ↦ (β x : ℂ)))
  have hiff_pow : (∀ x ∈ ψ.ker, β x = 1) ↔ β ^ charImgCard F K χ = 1 := by
    rw [ker_units_eq_pow_range (F := F) (K := K) χ]
    refine ⟨fun h ↦ MonoidHom.ext fun x ↦ ?_, fun h _ ⟨x, hx⟩ ↦ ?_⟩
    · rw [MonoidHom.pow_apply, ← map_pow]; exact h _ ⟨x, powMonoidHom_apply _ x⟩
    · rw [← hx, powMonoidHom_apply, map_pow, ← MonoidHom.pow_apply, h, MonoidHom.one_apply]
  change ∑ x : Fˣ, (β x : ℂ) * propInd ℂ (ψ x ≠ 1) = _
  rw [hterm, hsplit, sum_units_char_eq_propInd β, sum_filter_subgroup_units ψ.ker β,
    (charKerCard_def F K χ).symm, propInd_iff hiff_pow]

private lemma normUnits_map_algebraMap {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsQuadraticExtension F K] (x : Fˣ) :
    TauCeti.Algebra.normUnits F (Units.map (algebraMap F K : F →* K) x) = x ^ 2 := by
  let _ := Fintype.ofFinite F
  apply Units.ext; apply (algebraMap F K).injective
  rw [TauCeti.Algebra.coe_normUnits, algebraMap_norm_eq_pow_succ, Units.coe_map,
    MonoidHom.coe_ofClass, ← map_pow, pow_succ, FiniteField.pow_card,
    Units.val_pow_eq_pow_val, sq]

private lemma sum_units_add_filter_not_pow_card {F K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] [Fintype K] [DecidableEq K] [Algebra F K] (G : Kˣ → ℂ) :
    (∑ x : Fˣ, G (Units.map (algebraMap F K : F →* K) x)) +
        ∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦ ¬ (z : K) ^ Fintype.card F = (z : K)), G z =
      ∑ z : Kˣ, G z := by
  have himg : Finset.univ.filter (fun z : Kˣ ↦ (z : K) ^ Fintype.card F = (z : K)) =
      Finset.univ.image (Units.map (algebraMap F K : F →* K)) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap,
      TauCeti.mem_range_iff_exists_units_map_eq]
  rw [← Finset.sum_image (f := G) (g := Units.map (algebraMap F K : F →* K))
      (fun _ _ _ _ h ↦ Units.map_injective (algebraMap F K).injective h), ← himg]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun z : Kˣ ↦ (z : K) ^ Fintype.card F = (z : K)) G

private lemma sq_pow_eq_one_iff_pow_eq_one {F K : Type*} [Field F] [Finite F]
    [Field K] [Algebra F K] {χ : Kˣ →* ℂˣ} (hm_odd : Odd (charKerCard F K χ))
    (α : Fˣ →* ℂˣ) :
    (α ^ 2) ^ charImgCard F K χ = 1 ↔ α ^ charImgCard F K χ = 1 := by
  let _ := Fintype.ofFinite F
  let ℓ := charImgCard F K χ; let m := charKerCard F K χ
  have hℓm : ℓ * m = Fintype.card F - 1 := charImgCard_mul_charKerCard χ
  constructor
  · intro hsq
    have h2 : (α ^ ℓ) ^ 2 = 1 := by rwa [← hom_pow_mul, mul_comm ℓ 2, hom_pow_mul]
    have hm : (α ^ ℓ) ^ m = 1 := by
      ext x
      have hx_ord : x ^ (Fintype.card F - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp <| by
        simpa [Nat.card_units, Nat.card_eq_fintype_card] using orderOf_dvd_natCard x
      simp only [MonoidHom.pow_apply, MonoidHom.one_apply, Units.val_one]
      rw [← pow_mul, ← map_pow, hℓm, hx_ord, map_one, Units.val_one]
    have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr
      (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hm_odd))
    have hdvd := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr h2)
      (orderOf_dvd_iff_pow_eq_one.mpr hm)
    rwa [hcop, Nat.dvd_one, orderOf_eq_one_iff] at hdvd
  · intro h; rw [← hom_pow_mul, mul_comm 2 ℓ, hom_pow_mul, h, hom_one_pow]

private lemma sum_gl2C1_weight_mul {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] [Algebra.IsQuadraticExtension F K]
    (ω : Kˣ) (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (ε : Fˣ) {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    (χ : Kˣ →* ℂˣ) (k : ℕ) (β : Fˣ →* ℂˣ) :
    ∑ x : Fˣ, (β x : ℂ) * (case4Weight ω hω ε hr_sq hns χ k (gl2C1 x) : ℂ) =
      (((Fintype.card F : ℂ) + 1) / (2 * (charKerCard F K χ : ℂ) * (Fintype.card F : ℂ))) *
          (((Fintype.card F : ℂ) - 1) * propInd ℂ (β = 1) -
            (charKerCard F K χ : ℂ) * propInd ℂ (β ^ charImgCard F K χ = 1)) -
        (((Fintype.card F : ℂ) - 1) / 2) *
          ∑ x : Fˣ, (β x : ℂ) *
            (case4U F K ω hω χ k (Units.map (algebraMap F K : F →* K) x) : ℂ) := by
  rw [Finset.sum_congr rfl (fun x _ ↦ show (β x : ℂ) *
      (case4Weight ω hω ε hr_sq hns χ k (gl2C1 x) : ℂ) =
      (((Fintype.card F : ℂ) + 1) / (2 * (charKerCard F K χ : ℂ) * (Fintype.card F : ℂ))) *
        ((β x : ℂ) * propInd ℂ (χ (Units.map (algebraMap F K : F →* K) x) ≠ 1)) -
        (((Fintype.card F : ℂ) - 1) / 2) * ((β x : ℂ) *
          (case4U F K ω hω χ k (Units.map (algebraMap F K : F →* K) x) : ℂ)) by
        rw [case4Weight_gl2C1]; push_cast; rw [ofReal_propInd]; ring),
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_mul_propInd_ker_ne_one χ β]

private lemma sum_gl2C2_weight_mul {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] [Algebra.IsQuadraticExtension F K]
    (ω : Kˣ) (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (ε : Fˣ) {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    (χ : Kˣ →* ℂˣ) (k : ℕ) (β : Fˣ →* ℂˣ) :
    ∑ x : Fˣ, (β x : ℂ) * (case4Weight ω hω ε hr_sq hns χ k (gl2C2 x) : ℂ) =
      (1 / (2 * (charKerCard F K χ : ℂ) * (Fintype.card F : ℂ))) *
          (((Fintype.card F : ℂ) - 1) * propInd ℂ (β = 1) -
            (charKerCard F K χ : ℂ) * propInd ℂ (β ^ charImgCard F K χ = 1)) +
        (1 / 2) *
          ∑ x : Fˣ, (β x : ℂ) *
            (case4U F K ω hω χ k (Units.map (algebraMap F K : F →* K) x) : ℂ) := by
  rw [Finset.sum_congr rfl (fun x _ ↦ show (β x : ℂ) *
      (case4Weight ω hω ε hr_sq hns χ k (gl2C2 x) : ℂ) =
      (1 / (2 * (charKerCard F K χ : ℂ) * (Fintype.card F : ℂ))) *
        ((β x : ℂ) * propInd ℂ (χ (Units.map (algebraMap F K : F →* K) x) ≠ 1)) +
        (1 / 2) * ((β x : ℂ) *
          (case4U F K ω hω χ k (Units.map (algebraMap F K : F →* K) x) : ℂ)) by
        rw [case4Weight_gl2C2]; push_cast; rw [ofReal_propInd]; ring),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_mul_propInd_ker_ne_one χ β]

private lemma sum_gl2C3_weight_mul {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] [Algebra.IsQuadraticExtension F K]
    (ω : Kˣ) (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    (χ : Kˣ →* ℂˣ) {k : ℕ} (hk_pos : 0 < k) (hk_le : k ≤ Fintype.card F - 1)
    (α β : Fˣ →* ℂˣ) :
    ∑ p ∈ (Finset.univ : Finset (Fˣ × Fˣ)).filter (fun p ↦ p.1 ≠ p.2),
        (α p.1 : ℂ) * (β p.2 : ℂ) *
          (case4Weight ω hω ε hr_sq hns χ k (gl2C3 p.1 p.2) : ℂ) =
      ((Fintype.card F : ℂ) - 1) / ((charKerCard F K χ : ℂ) * (Fintype.card F : ℂ)) *
        ((sigmaVal ε k α : ℂ) - 1) * propInd ℂ (α * β = 1) := by
  rw [Finset.sum_congr rfl (fun p hp ↦ show (α p.1 : ℂ) * (β p.2 : ℂ) *
      (case4Weight ω hω ε hr_sq hns χ k (gl2C3 p.1 p.2) : ℂ) =
      (1 / ((k : ℂ) * (charKerCard F K χ : ℂ) * (Fintype.card F : ℂ))) *
        (((diffPairSet ε k (p.1 / p.2)).card : ℂ) * (α p.1 : ℂ) * (β p.2 : ℂ)) by
        rw [case4Weight_gl2C3 _ _ _ _ _ _ _ (Finset.mem_filter.mp hp).2]; push_cast; ring),
    ← Finset.mul_sum, sum_card_diffPairSet_mul hε hk_pos hk_le α β]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  field_simp [hk_ne]

private lemma sum_gl2C4_norm_mul_case4U {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] [Algebra F K] [Algebra.IsQuadraticExtension F K]
    (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ} (hm_odd : Odd (charKerCard F K χ))
    {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    (hωε : Units.map (algebraMap F K : F →* K) ε = ω ^ (Fintype.card F + 1))
    (k : ℕ) (α : Fˣ →* ℂˣ) :
    ∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦ ¬ (z : K) ^ Fintype.card F = (z : K)),
        (α (TauCeti.Algebra.normUnits F z) : ℂ) * (case4U F K ω hω χ k z : ℂ) =
      ((k : ℂ) * ((Fintype.card F : ℂ) + 1) /
          ((charKerCard F K χ : ℂ) * (Fintype.card F : ℂ))) * propInd ℂ (α = 1) +
        (1 / (Fintype.card F : ℂ)) * propInd ℂ (α ^ charImgCard F K χ = 1) -
      ∑ x : Fˣ, ((α ^ 2) x : ℂ) *
        (case4U F K ω hω χ k (Units.map (algebraMap F K : F →* K) x) : ℂ) := by
  have hU_tot := sum_units_add_filter_not_pow_card (F := F)
    (fun z : Kˣ ↦ (α (TauCeti.Algebra.normUnits F z) : ℂ) * (case4U F K ω hω χ k z : ℂ))
  have hsum : (∑ x : Fˣ,
        (α (TauCeti.Algebra.normUnits F (Units.map (algebraMap F K : F →* K) x)) : ℂ) *
          (case4U F K ω hω χ k (Units.map (algebraMap F K : F →* K) x) : ℂ)) =
      ∑ x : Fˣ, ((α ^ 2) x : ℂ) *
        (case4U F K ω hω χ k (Units.map (algebraMap F K : F →* K) x) : ℂ) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [normUnits_map_algebraMap, map_pow, ← MonoidHom.pow_apply]
  rw [sum_norm_mul_case4U hodd hm_odd hω hε hωε k α, hsum] at hU_tot
  exact eq_sub_of_add_eq' hU_tot

end Case4EigenvaluesHelpers

section Case4Eigenvalues

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

/-- Eigenvalue of `case4Weight` on linear characters `L_α` (`Proposition \ref{last}`). -/
theorem charEigenvalue_case4Weight_GL2Linear
    (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ} (hneg : χ (-1) = -1)
    {k : ℕ} (hk_pos : 0 < k) (hk_le : k ≤ Fintype.card F - 1)
    {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    (hωε : Units.map (algebraMap F K : F →* K) ε = ω ^ (Fintype.card F + 1))
    {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    (α : Fˣ →* ℂˣ) :
    charEigenvalue (case4Weight ω hω ε hr_sq hns χ k)
        (TauCeti.GL2Linear F α).character =
      ((charImgCard F K χ : ℂ) * ((Fintype.card F : ℂ) + 1) / 2) *
          ((sigmaVal ε k α : ℂ) * propInd ℂ (α ^ 2 = 1) +
            (k : ℂ) * propInd ℂ (α = 1)) -
        propInd ℂ (α ^ charImgCard F K χ = 1) := by
  have : Finite K := Module.finite_of_finite F; let _ := Fintype.ofFinite K; classical
  have hm_odd : Odd (charKerCard F K χ) := odd_charKerCard_of_apply_neg_one hodd hneg
  have hm_ne : (charKerCard F K χ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (charKerCard_pos χ).ne'
  have hq_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hq_eq : (Fintype.card F : ℂ) = (charImgCard F K χ : ℂ) * (charKerCard F K χ : ℂ) + 1 :=
    eq_add_of_sub_eq (charImgCard_mul_charKerCard_cast (K := K) χ).symm
  let f : GL (Fin 2) F → ℂ := fun g ↦
    (TauCeti.GL2Linear F α).character g * (case4Weight ω hω ε hr_sq hns χ k g : ℂ)
  have h2sum := two_mul_sum_gl2_of_isConj_invariant hr_sq hns f fun g h hc ↦ by
    dsimp only [f]
    rw [fdrep_char_eq_of_isConj (TauCeti.GL2Linear F α) hc, case4Weight_isConj _ _ _ _ _ _ _ hc]
  have hc1 : (∑ x : Fˣ, f (gl2C1 x)) =
      ∑ x : Fˣ, ((α ^ 2) x : ℂ) * (case4Weight ω hω ε hr_sq hns χ k (gl2C1 x) : ℂ) :=
    Finset.sum_congr rfl fun x _ ↦ by
      dsimp only [f]; rw [character_GL2Linear_gl2C1, map_pow, MonoidHom.pow_apply]
  have hc2 : (∑ x : Fˣ, f (gl2C2 x)) =
      ∑ x : Fˣ, ((α ^ 2) x : ℂ) * (case4Weight ω hω ε hr_sq hns χ k (gl2C2 x) : ℂ) :=
    Finset.sum_congr rfl fun x _ ↦ by
      dsimp only [f]; rw [character_GL2Linear_gl2C2, map_pow, MonoidHom.pow_apply]
  have hc3 : (∑ p ∈ (Finset.univ : Finset (Fˣ × Fˣ)).filter (fun p ↦ p.1 ≠ p.2),
        f (gl2C3 p.1 p.2)) =
      ∑ p ∈ (Finset.univ : Finset (Fˣ × Fˣ)).filter (fun p ↦ p.1 ≠ p.2),
        (α p.1 : ℂ) * (α p.2 : ℂ) * (case4Weight ω hω ε hr_sq hns χ k (gl2C3 p.1 p.2) : ℂ) :=
    Finset.sum_congr rfl fun p _ ↦ by
      dsimp only [f]; rw [character_GL2Linear_gl2C3, map_mul, Units.val_mul]
  have hc4 : (∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦ ¬ (z : K) ^ Fintype.card F = (z : K)),
        f (gl2C4 r hr_sq hns z)) =
      ∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦ ¬ (z : K) ^ Fintype.card F = (z : K)),
        (α (TauCeti.Algebra.normUnits F z) : ℂ) * (case4U F K ω hω χ k z : ℂ) :=
    Finset.sum_congr rfl fun z hz ↦ by
      have hz' := (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (z : K)).not.mp
        (Finset.mem_filter.mp hz).2
      dsimp only [f]
      rw [character_GL2Linear_gl2C4, case4Weight_gl2C4 hodd hm_odd ω hω ε hr_sq hns k hz']
  have hL1 : (TauCeti.GL2Linear F α).character 1 = 1 := by
    rw [TauCeti.character_GL2Linear, map_one, map_one, Units.val_one]
  rw [charEigenvalue_def, hL1, inv_one, one_mul]
  change 2 * ∑ g, f g = _ at h2sum
  rw [hc1, hc2, hc3, hc4, sum_gl2C1_weight_mul, sum_gl2C2_weight_mul,
    sum_gl2C3_weight_mul ω hω hε hr_sq hns χ hk_pos hk_le α α,
    sum_gl2C4_norm_mul_case4U hodd hm_odd hω hε hωε k α,
    propInd_iff (sq_pow_eq_one_iff_pow_eq_one hm_odd α),
    show α * α = α ^ 2 from (sq α).symm] at h2sum
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [h2sum]; field_simp [hm_ne, hq_ne]; rw [hq_eq]; ring

/-- Eigenvalue of `case4Weight` on Steinberg twist characters `S_α` (`Proposition \ref{last}`). -/
theorem charEigenvalue_case4Weight_GL2SteinbergTwist
    (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ} (hneg : χ (-1) = -1)
    {k : ℕ} (hk_pos : 0 < k) (hk_le : k ≤ Fintype.card F - 1)
    {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    (hωε : Units.map (algebraMap F K : F →* K) ε = ω ^ (Fintype.card F + 1))
    {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    (α : Fˣ →* ℂˣ) :
    charEigenvalue (case4Weight ω hω ε hr_sq hns χ k)
        (TauCeti.GL2SteinbergTwist F α).character =
      ((charImgCard F K χ : ℂ) * ((Fintype.card F : ℂ) + 1) / (2 * (Fintype.card F : ℂ))) *
          ((sigmaVal ε k α : ℂ) * propInd ℂ (α ^ 2 = 1) -
            (k : ℂ) * propInd ℂ (α = 1)) -
        propInd ℂ (α ^ charImgCard F K χ = 1) := by
  have : Finite K := Module.finite_of_finite F; let _ := Fintype.ofFinite K; classical
  have hm_odd : Odd (charKerCard F K χ) := odd_charKerCard_of_apply_neg_one hodd hneg
  have hm_ne : (charKerCard F K χ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (charKerCard_pos χ).ne'
  have hq_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hq_eq : (Fintype.card F : ℂ) = (charImgCard F K χ : ℂ) * (charKerCard F K χ : ℂ) + 1 :=
    eq_add_of_sub_eq (charImgCard_mul_charKerCard_cast (K := K) χ).symm
  let f : GL (Fin 2) F → ℂ := fun g ↦
    (TauCeti.GL2SteinbergTwist F α).character g * (case4Weight ω hω ε hr_sq hns χ k g : ℂ)
  have h2sum := two_mul_sum_gl2_of_isConj_invariant hr_sq hns f fun g h hc ↦ by
    dsimp only [f]
    rw [fdrep_char_eq_of_isConj (TauCeti.GL2SteinbergTwist F α) hc,
      case4Weight_isConj _ _ _ _ _ _ _ hc]
  have hc1 : (∑ x : Fˣ, f (gl2C1 x)) =
      (Fintype.card F : ℂ) *
        ∑ x : Fˣ, ((α ^ 2) x : ℂ) * (case4Weight ω hω ε hr_sq hns χ k (gl2C1 x) : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [f]; rw [character_GL2SteinbergTwist_gl2C1, map_pow, MonoidHom.pow_apply]; ring
  have hc2 : (∑ x : Fˣ, f (gl2C2 x)) = 0 := Finset.sum_eq_zero fun x _ ↦ by
    dsimp only [f]; rw [character_GL2SteinbergTwist_gl2C2, zero_mul]
  have hc3 : (∑ p ∈ (Finset.univ : Finset (Fˣ × Fˣ)).filter (fun p ↦ p.1 ≠ p.2),
        f (gl2C3 p.1 p.2)) =
      ∑ p ∈ (Finset.univ : Finset (Fˣ × Fˣ)).filter (fun p ↦ p.1 ≠ p.2),
        (α p.1 : ℂ) * (α p.2 : ℂ) * (case4Weight ω hω ε hr_sq hns χ k (gl2C3 p.1 p.2) : ℂ) :=
    Finset.sum_congr rfl fun p hp ↦ by
      dsimp only [f]
      rw [character_GL2SteinbergTwist_gl2C3 _ (Finset.mem_filter.mp hp).2, map_mul, Units.val_mul]
  have hc4 : (∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦ ¬ (z : K) ^ Fintype.card F = (z : K)),
        f (gl2C4 r hr_sq hns z)) =
      -∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦ ¬ (z : K) ^ Fintype.card F = (z : K)),
        (α (TauCeti.Algebra.normUnits F z) : ℂ) * (case4U F K ω hω χ k z : ℂ) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz' := (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (z : K)).not.mp
      (Finset.mem_filter.mp hz).2
    dsimp only [f]
    rw [character_GL2SteinbergTwist_gl2C4 hr_sq hns α hz',
      case4Weight_gl2C4 hodd hm_odd ω hω ε hr_sq hns k hz']; ring
  have hS1 : (TauCeti.GL2SteinbergTwist F α).character 1 = (Fintype.card F : ℂ) := by
    rw [show (1 : GL (Fin 2) F) = gl2C1 1 by rw [gl2C1_def, map_one],
      character_GL2SteinbergTwist_gl2C1, one_pow, map_one, Units.val_one, mul_one]
  rw [charEigenvalue_def, hS1]
  change 2 * ∑ g, f g = _ at h2sum
  rw [hc1, hc2, hc3, hc4, sum_gl2C1_weight_mul,
    sum_gl2C3_weight_mul ω hω hε hr_sq hns χ hk_pos hk_le α α,
    sum_gl2C4_norm_mul_case4U hodd hm_odd hω hε hωε k α,
    propInd_iff (sq_pow_eq_one_iff_pow_eq_one hm_odd α),
    show α * α = α ^ 2 from (sq α).symm] at h2sum
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hq_ne)
  rw [show 2 * (Fintype.card F : ℂ) * ((Fintype.card F : ℂ)⁻¹ * ∑ g, f g) = 2 * ∑ g, f g by
      field_simp [hq_ne], h2sum]
  field_simp [hm_ne, hq_ne]; rw [hq_eq]; ring

/-- Eigenvalue of `case4Weight` on principal-series characters `P_{α,β}`
(`Proposition \ref{last}`). -/
theorem charEigenvalue_case4Weight_GL2PrincipalSeries
    (χ : Kˣ →* ℂˣ) {k : ℕ} (hk_pos : 0 < k) (hk_le : k ≤ Fintype.card F - 1)
    {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    (α β : Fˣ →* ℂˣ) :
    charEigenvalue (case4Weight ω hω ε hr_sq hns χ k)
        (TauCeti.GL2PrincipalSeries F α β).character =
      (charImgCard F K χ : ℂ) * (sigmaVal ε k α : ℂ) * propInd ℂ (α * β = 1) -
        propInd ℂ ((α * β) ^ charImgCard F K χ = 1) := by
  have : Finite K := Module.finite_of_finite F; let _ := Fintype.ofFinite K; classical
  have hm_ne : (charKerCard F K χ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (charKerCard_pos χ).ne'
  have hq_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hq1_ne : (Fintype.card F : ℂ) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card F)
  have hq_eq : (Fintype.card F : ℂ) = (charImgCard F K χ : ℂ) * (charKerCard F K χ : ℂ) + 1 :=
    eq_add_of_sub_eq (charImgCard_mul_charKerCard_cast (K := K) χ).symm
  let f : GL (Fin 2) F → ℂ := fun g ↦
    (TauCeti.GL2PrincipalSeries F α β).character g * (case4Weight ω hω ε hr_sq hns χ k g : ℂ)
  have h2sum := two_mul_sum_gl2_of_isConj_invariant hr_sq hns f fun g h hc ↦ by
    dsimp only [f]
    rw [fdrep_char_eq_of_isConj (TauCeti.GL2PrincipalSeries F α β) hc,
      case4Weight_isConj _ _ _ _ _ _ _ hc]
  have hc1 : (∑ x : Fˣ, f (gl2C1 x)) =
      ((Fintype.card F : ℂ) + 1) *
        ∑ x : Fˣ, ((α * β) x : ℂ) * (case4Weight ω hω ε hr_sq hns χ k (gl2C1 x) : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [f]
    rw [character_GL2PrincipalSeries_gl2C1, MonoidHom.mul_apply, Units.val_mul]; ring
  have hc2 : (∑ x : Fˣ, f (gl2C2 x)) =
      ∑ x : Fˣ, ((α * β) x : ℂ) * (case4Weight ω hω ε hr_sq hns χ k (gl2C2 x) : ℂ) :=
    Finset.sum_congr rfl fun x _ ↦ by
      dsimp only [f]; rw [character_GL2PrincipalSeries_gl2C2, MonoidHom.mul_apply, Units.val_mul]
  let P3 := (Finset.univ : Finset (Fˣ × Fˣ)).filter (fun p ↦ p.1 ≠ p.2)
  have hc3_swap : (∑ p ∈ P3, (α p.2 : ℂ) * (β p.1 : ℂ) *
        (case4Weight ω hω ε hr_sq hns χ k (gl2C3 p.1 p.2) : ℂ)) =
      ∑ p ∈ P3, (α p.1 : ℂ) * (β p.2 : ℂ) *
        (case4Weight ω hω ε hr_sq hns χ k (gl2C3 p.1 p.2) : ℂ) := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩)
      (fun a _ b _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.symm⟩, rfl⟩)
      fun p hp ↦ ?_
    have hpne := (Finset.mem_filter.mp hp).2; dsimp only
    rw [case4Weight_gl2C3 _ _ _ _ _ _ _ hpne.symm, case4Weight_gl2C3 _ _ _ _ _ _ _ hpne,
      show p.2 / p.1 = (p.1 / p.2)⁻¹ by rw [inv_div], card_diffPairSet_inv]
  have hc3 : (∑ p ∈ P3, f (gl2C3 p.1 p.2)) =
      2 * (((Fintype.card F : ℂ) - 1) / ((charKerCard F K χ : ℂ) * (Fintype.card F : ℂ)) *
        ((sigmaVal ε k α : ℂ) - 1) * propInd ℂ (α * β = 1)) := by
    have hsplit3 : (∑ p ∈ P3, f (gl2C3 p.1 p.2)) =
        (∑ p ∈ P3, (α p.1 : ℂ) * (β p.2 : ℂ) *
          (case4Weight ω hω ε hr_sq hns χ k (gl2C3 p.1 p.2) : ℂ)) +
        ∑ p ∈ P3, (α p.2 : ℂ) * (β p.1 : ℂ) *
          (case4Weight ω hω ε hr_sq hns χ k (gl2C3 p.1 p.2) : ℂ) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      dsimp only [f]
      rw [character_GL2PrincipalSeries_gl2C3 _ _ (Finset.mem_filter.mp hp).2]; ring
    rw [hsplit3, hc3_swap, ← two_mul, sum_gl2C3_weight_mul ω hω hε hr_sq hns χ hk_pos hk_le α β]
  have hc4 : (∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦ ¬ (z : K) ^ Fintype.card F = (z : K)),
        f (gl2C4 r hr_sq hns z)) = 0 := Finset.sum_eq_zero fun z hz ↦ by
    have hz' := (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (z : K)).not.mp
      (Finset.mem_filter.mp hz).2
    dsimp only [f]; rw [character_GL2PrincipalSeries_gl2C4 hr_sq hns α β hz', zero_mul]
  have hP1 : (TauCeti.GL2PrincipalSeries F α β).character 1 = (Fintype.card F : ℂ) + 1 := by
    rw [show (1 : GL (Fin 2) F) = gl2C1 1 by rw [gl2C1_def, map_one],
      character_GL2PrincipalSeries_gl2C1, map_one, map_one, Units.val_one, mul_one, mul_one]
  rw [charEigenvalue_def, hP1]
  change 2 * ∑ g, f g = _ at h2sum
  rw [hc1, hc2, hc3, hc4, sum_gl2C1_weight_mul, sum_gl2C2_weight_mul] at h2sum
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hq1_ne)
  rw [show 2 * ((Fintype.card F : ℂ) + 1) * (((Fintype.card F : ℂ) + 1)⁻¹ * ∑ g, f g) =
      2 * ∑ g, f g by field_simp [hq1_ne], h2sum]
  field_simp [hm_ne, hq_ne]; rw [hq_eq]; ring

/-- Eigenvalue of `case4Weight` on cuspidal virtual characters `W_λ`
(`Proposition \ref{last}`). -/
theorem charEigenvalue_case4Weight_GL2CuspidalVirtualCharacter
    (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ} (hneg : χ (-1) = -1)
    (k : ℕ) {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    {ε : Fˣ} {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {lam : Kˣ →* ℂˣ}
    (hlam : lam.comp (powMonoidHom (Fintype.card F)) ≠ lam) :
    charEigenvalue (case4Weight ω hω ε hr_sq hns χ k)
        (TauCeti.GL2CuspidalVirtualCharacter F K lam ψ).1 =
      (1 + (k : ℂ) * ((Fintype.card F : ℂ) + 1) / ((Fintype.card F : ℂ) - 1)) *
        propInd ℂ (lam ^ (2 * charImgCard F K χ) = 1) := by
  have : Finite K := Module.finite_of_finite F; let _ := Fintype.ofFinite K; classical
  have hm_odd : Odd (charKerCard F K χ) := odd_charKerCard_of_apply_neg_one hodd hneg
  have hm_ne : (charKerCard F K χ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (charKerCard_pos χ).ne'
  have hq_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hqm1_ne : (Fintype.card F : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (Fintype.one_lt_card (α := F)).ne')
  let β_lam : Fˣ →* ℂˣ := lam.comp (Units.map (algebraMap F K : F →* K))
  let f : GL (Fin 2) F → ℂ := fun g ↦
    (TauCeti.GL2CuspidalVirtualCharacter F K lam ψ).1 g *
      (case4Weight ω hω ε hr_sq hns χ k g : ℂ)
  have h2sum := two_mul_sum_gl2_of_isConj_invariant hr_sq hns f fun g h hc ↦ by
    dsimp only [f]
    rw [TauCeti.ClassFunction.eq_of_isConj (TauCeti.GL2CuspidalVirtualCharacter F K lam ψ) hc,
      case4Weight_isConj _ _ _ _ _ _ _ hc]
  have hc1 : (∑ x : Fˣ, f (gl2C1 x)) =
      ((Fintype.card F : ℂ) - 1) *
        ∑ x : Fˣ, (β_lam x : ℂ) * (case4Weight ω hω ε hr_sq hns χ k (gl2C1 x) : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [f, β_lam]; rw [gl2CuspidalVirtualCharacter_gl2C1, MonoidHom.comp_apply]; ring
  have hc2 : (∑ x : Fˣ, f (gl2C2 x)) =
      -∑ x : Fˣ, (β_lam x : ℂ) * (case4Weight ω hω ε hr_sq hns χ k (gl2C2 x) : ℂ) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [f, β_lam]
    rw [gl2CuspidalVirtualCharacter_gl2C2 lam hψ, MonoidHom.comp_apply]; ring
  have hc3 : (∑ p ∈ (Finset.univ : Finset (Fˣ × Fˣ)).filter (fun p ↦ p.1 ≠ p.2),
        f (gl2C3 p.1 p.2)) = 0 := Finset.sum_eq_zero fun p hp ↦ by
    dsimp only [f]
    rw [gl2CuspidalVirtualCharacter_gl2C3 lam ψ (Finset.mem_filter.mp hp).2, zero_mul]
  let P4 := Finset.univ.filter (fun z : Kˣ ↦ ¬ (z : K) ^ Fintype.card F = (z : K))
  have hnot_fix : ∀ {z : Kˣ}, z ∈ P4 → ¬ ((z ^ Fintype.card F : Kˣ) : K) ^ Fintype.card F =
      ((z ^ Fintype.card F : Kˣ) : K) := fun {z} hz hpow ↦ by
    rw [← Units.val_pow_eq_pow_val, pow_card_pow_card_units] at hpow
    exact (Finset.mem_filter.mp hz).2 (Units.val_pow_eq_pow_val z _ ▸ hpow.symm)
  have hc4_frob : (∑ z ∈ P4, (lam (z ^ Fintype.card F) : ℂ) * (case4U F K ω hω χ k z : ℂ)) =
      ∑ z ∈ P4, (lam z : ℂ) * (case4U F K ω hω χ k z : ℂ) :=
    Finset.sum_bij (fun z _ ↦ z ^ Fintype.card F)
      (fun _ hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_fix hz⟩)
      (fun a _ b _ h ↦ by
        have h' := congrArg (· ^ Fintype.card F) h
        rwa [pow_card_pow_card_units, pow_card_pow_card_units] at h')
      (fun z hz ↦ ⟨z ^ Fintype.card F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_fix hz⟩,
        pow_card_pow_card_units z⟩)
      (fun z _ ↦ by rw [case4U_pow_card hodd hm_odd hω k z])
  have hc4 : (∑ z ∈ P4, f (gl2C4 r hr_sq hns z)) =
      -(2 * ∑ z ∈ P4, (lam z : ℂ) * (case4U F K ω hω χ k z : ℂ)) := by
    have hterm : ∀ z ∈ P4, f (gl2C4 r hr_sq hns z) =
        -((lam z : ℂ) * (case4U F K ω hω χ k z : ℂ) +
          (lam (z ^ Fintype.card F) : ℂ) * (case4U F K ω hω χ k z : ℂ)) := fun z hz ↦ by
      have hz' := (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (z : K)).not.mp
        (Finset.mem_filter.mp hz).2
      dsimp only [f]
      rw [gl2CuspidalVirtualCharacter_gl2C4 hr_sq hns lam ψ hz',
        case4Weight_gl2C4 hodd hm_odd ω hω ε hr_sq hns k hz']; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib, hc4_frob,
      ← two_mul]
  have hU_tot := sum_units_add_filter_not_pow_card (F := F)
    (fun z : Kˣ ↦ (lam z : ℂ) * (case4U F K ω hω χ k z : ℂ))
  rw [sum_cuspidal_mul_case4U hodd χ hlam hω k] at hU_tot
  have hW1 : (TauCeti.GL2CuspidalVirtualCharacter F K lam ψ).1 1 = (Fintype.card F : ℂ) - 1 := by
    rw [show (1 : GL (Fin 2) F) = gl2C1 1 by rw [gl2C1_def, map_one],
      gl2CuspidalVirtualCharacter_gl2C1, map_one, map_one, Units.val_one, mul_one]
  have hβ_sum : (∑ x : Fˣ, (β_lam x : ℂ) *
        (case4U F K ω hω χ k (Units.map (algebraMap F K : F →* K) x) : ℂ)) =
      ∑ x : Fˣ, (lam (Units.map (algebraMap F K : F →* K) x) : ℂ) *
        (case4U F K ω hω χ k (Units.map (algebraMap F K : F →* K) x) : ℂ) := rfl
  rw [charEigenvalue_def, hW1]
  change 2 * ∑ g, f g = _ at h2sum
  rw [hc1, hc2, hc3, hc4, sum_gl2C1_weight_mul, sum_gl2C2_weight_mul, hβ_sum,
    eq_sub_of_add_eq' hU_tot] at h2sum
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hqm1_ne)
  rw [show 2 * ((Fintype.card F : ℂ) - 1) * (((Fintype.card F : ℂ) - 1)⁻¹ * ∑ g, f g) =
      2 * ∑ g, f g by field_simp [hqm1_ne], h2sum]
  field_simp [hm_ne, hq_ne, hqm1_ne]; ring

end Case4Eigenvalues

/-! ### 6. Remark 4.3 and Case 4 Upper Bound (`card_le_case4`) -/

section Case4Bounds

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

/-- Eigenvalue of `case4Weight` at the trivial character `L_1` is `k * ℓ * (q + 1) - 1`
(`Remark 4.3`). -/
theorem charEigenvalue_case4Weight_GL2Linear_one
    (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ} (hneg : χ (-1) = -1)
    {k : ℕ} (hk_pos : 0 < k) (hk_le : k ≤ Fintype.card F - 1)
    {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    (hωε : Units.map (algebraMap F K : F →* K) ε = ω ^ (Fintype.card F + 1))
    {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F)) :
    charEigenvalue (case4Weight ω hω ε hr_sq hns χ k)
        (TauCeti.GL2Linear F 1).character =
      (k : ℂ) * (charImgCard F K χ : ℂ) * ((Fintype.card F : ℂ) + 1) - 1 := by
  rw [charEigenvalue_case4Weight_GL2Linear hodd hneg hk_pos hk_le hω hε hωε hr_sq hns 1,
    hom_one_pow, hom_one_pow, propInd_of_true _ rfl, sigmaVal_one ε hk_pos,
    Complex.ofReal_natCast]
  ring

/-- Eigenvalue of `case4Weight` at the untwisted Steinberg character `S_1` is `-1`
(`Remark 4.3`). -/
theorem charEigenvalue_case4Weight_GL2SteinbergTwist_one
    (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ} (hneg : χ (-1) = -1)
    {k : ℕ} (hk_pos : 0 < k) (hk_le : k ≤ Fintype.card F - 1)
    {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    (hωε : Units.map (algebraMap F K : F →* K) ε = ω ^ (Fintype.card F + 1))
    {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F)) :
    charEigenvalue (case4Weight ω hω ε hr_sq hns χ k)
        (TauCeti.GL2SteinbergTwist F 1).character = -1 := by
  rw [charEigenvalue_case4Weight_GL2SteinbergTwist hodd hneg hk_pos hk_le hω hε hωε hr_sq hns 1,
    hom_one_pow, hom_one_pow, propInd_of_true _ rfl, sigmaVal_one ε hk_pos,
    Complex.ofReal_natCast]
  ring

/-- Row sum of `case4Weight` over `GL₂(F)` is `k * ℓ * (q + 1) - 1` (`Remark 4.3`). -/
theorem sum_case4Weight_eq
    (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ} (hneg : χ (-1) = -1)
    {k : ℕ} (hk_pos : 0 < k) (hk_le : k ≤ Fintype.card F - 1)
    {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    (hωε : Units.map (algebraMap F K : F →* K) ε = ω ^ (Fintype.card F + 1))
    {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F)) :
    ∑ g : GL (Fin 2) F, case4Weight ω hω ε hr_sq hns χ k g =
      (k : ℝ) * (charImgCard F K χ : ℝ) * ((Fintype.card F : ℝ) + 1) - 1 := by
  have heig := charEigenvalue_case4Weight_GL2Linear_one hodd hneg hk_pos hk_le hω hε hωε hr_sq hns
  have htriv : ∀ g : GL (Fin 2) F, (TauCeti.GL2Linear F 1).character g = 1 := fun g ↦ by
    rw [TauCeti.character_GL2Linear, MonoidHom.one_apply, Units.val_one]
  rw [charEigenvalue_def, htriv 1, inv_one, one_mul] at heig
  exact Complex.ofReal_injective (by simpa [htriv, Complex.ofReal_sum] using heig)

/-- Every real eigenvalue of `groupDiffMatrix (case4Weight ...)` is at least `-1`
(`Remark 4.3`). -/
theorem spectrum_real_groupDiffMatrix_case4Weight_subset_Ici
    (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ} (hneg : χ (-1) = -1)
    {k : ℕ} (hk_pos : 0 < k) (hk_le : k ≤ Fintype.card F - 1)
    {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    (hωε : Units.map (algebraMap F K : F →* K) ε = ω ^ (Fintype.card F + 1))
    {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F)) :
    spectrum ℝ (groupDiffMatrix (case4Weight ω hω ε hr_sq hns χ k)) ⊆ Set.Ici (-1) := by
  have hsymm := isSymmGroupWeight_case4Weight hodd ω hω ε hr_sq hns χ k
  rw [spectrum_real_groupDiffMatrix hsymm (case4Weight_conj ω hω ε hr_sq hns χ k)]
  rintro _ ⟨θ, hθ, rfl⟩
  have hof := ofReal_re_charEigenvalue hsymm hθ
  let ψ₀ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ₀ : ψ₀ ≠ 1 := (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F).ne_one
  rw [irreducibleCharacters_GL2_eq_union_univ (F := F) (K := K) hψ₀] at hθ
  rw [Set.mem_Ici]
  rcases hθ with (((⟨α, rfl⟩ | ⟨α, rfl⟩) | ⟨⟨α, β⟩, _, rfl⟩) | ⟨lam, hlam, rfl⟩)
  · have hre : (charEigenvalue (case4Weight ω hω ε hr_sq hns χ k)
          (TauCeti.GL2Linear F α).character).re =
        ((charImgCard F K χ : ℝ) * ((Fintype.card F : ℝ) + 1) / 2) *
            (sigmaVal ε k α * propInd ℝ (α ^ 2 = 1) + (k : ℝ) * propInd ℝ (α = 1)) -
          propInd ℝ (α ^ charImgCard F K χ = 1) :=
      Complex.ofReal_injective (by
        rw [hof,
          charEigenvalue_case4Weight_GL2Linear hodd hneg hk_pos hk_le hω hε hωε hr_sq hns α]
        push_cast; simp only [ofReal_propInd])
    have hmul_nn : 0 ≤ ((charImgCard F K χ : ℝ) * ((Fintype.card F : ℝ) + 1) / 2) *
        (sigmaVal ε k α * propInd ℝ (α ^ 2 = 1) + (k : ℝ) * propInd ℝ (α = 1)) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg (sigmaVal_nonneg ε k α) propInd_nonneg)
        (mul_nonneg (Nat.cast_nonneg k) propInd_nonneg))
    have hle1 : propInd ℝ (α ^ charImgCard F K χ = 1) ≤ 1 := propInd_le_one
    linarith
  · have hre : (charEigenvalue (case4Weight ω hω ε hr_sq hns χ k)
          (TauCeti.GL2SteinbergTwist F α).character).re =
        ((charImgCard F K χ : ℝ) * ((Fintype.card F : ℝ) + 1) / (2 * (Fintype.card F : ℝ))) *
            (sigmaVal ε k α * propInd ℝ (α ^ 2 = 1) - (k : ℝ) * propInd ℝ (α = 1)) -
          propInd ℝ (α ^ charImgCard F K χ = 1) :=
      Complex.ofReal_injective (by
        rw [hof, charEigenvalue_case4Weight_GL2SteinbergTwist hodd hneg hk_pos hk_le
          hω hε hωε hr_sq hns α]
        push_cast; simp only [ofReal_propInd])
    have hle1 : propInd ℝ (α ^ charImgCard F K χ = 1) ≤ 1 := propInd_le_one
    by_cases hα : α = 1
    · subst hα
      rw [hom_one_pow, propInd_of_true _ rfl, sigmaVal_one ε hk_pos, sub_self, mul_zero,
        zero_sub] at hre
      linarith
    · rw [propInd_of_false _ hα, mul_zero, sub_zero] at hre
      have hmul_nn : 0 ≤ ((charImgCard F K χ : ℝ) * ((Fintype.card F : ℝ) + 1) /
          (2 * (Fintype.card F : ℝ))) * (sigmaVal ε k α * propInd ℝ (α ^ 2 = 1)) :=
        mul_nonneg (by positivity) (mul_nonneg (sigmaVal_nonneg ε k α) propInd_nonneg)
      linarith
  · have hre : (charEigenvalue (case4Weight ω hω ε hr_sq hns χ k)
          (TauCeti.GL2PrincipalSeries F α β).character).re =
        (charImgCard F K χ : ℝ) * sigmaVal ε k α * propInd ℝ (α * β = 1) -
          propInd ℝ ((α * β) ^ charImgCard F K χ = 1) :=
      Complex.ofReal_injective (by
        rw [hof, charEigenvalue_case4Weight_GL2PrincipalSeries χ hk_pos hk_le hω hε hr_sq hns α β]
        push_cast; simp only [ofReal_propInd])
    have hmul_nn : 0 ≤ (charImgCard F K χ : ℝ) * sigmaVal ε k α * propInd ℝ (α * β = 1) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sigmaVal_nonneg ε k α)) propInd_nonneg
    have hle1 : propInd ℝ ((α * β) ^ charImgCard F K χ = 1) ≤ 1 := propInd_le_one
    linarith
  · have hre : (charEigenvalue (case4Weight ω hω ε hr_sq hns χ k)
          (TauCeti.GL2CuspidalVirtualCharacter F K lam ψ₀).1).re =
        (1 + (k : ℝ) * ((Fintype.card F : ℝ) + 1) / ((Fintype.card F : ℝ) - 1)) *
          propInd ℝ (lam ^ (2 * charImgCard F K χ) = 1) :=
      Complex.ofReal_injective (by
        rw [hof, charEigenvalue_case4Weight_GL2CuspidalVirtualCharacter hodd hneg k hω
          hr_sq hns hψ₀ hlam]
        push_cast; simp only [ofReal_propInd])
    have hqm1_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 :=
      sub_pos.mpr (Nat.one_lt_cast.mpr Fintype.one_lt_card)
    have hmul_nn : 0 ≤ (1 + (k : ℝ) * ((Fintype.card F : ℝ) + 1) / ((Fintype.card F : ℝ) - 1)) *
        propInd ℝ (lam ^ (2 * charImgCard F K χ) = 1) :=
      mul_nonneg (add_nonneg zero_le_one
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hqm1_pos.le)) propInd_nonneg
    linarith

private lemma ncard_le_div_of_real_le_div {α : Type*} {S : Set α} {N d : ℕ}
    (hd : 0 < d) (hreal : (S.ncard : ℝ) ≤ (N : ℝ) / (d : ℝ)) : S.ncard ≤ N / d := by
  have hmulR : ((S.ncard * d : ℕ) : ℝ) ≤ (N : ℝ) := by
    push_cast; exact (le_div_iff₀ (Nat.cast_pos.mpr hd)).mp hreal
  exact (Nat.le_div_iff_mul_le hd).mpr (by exact_mod_cast hmulR)

/-- **Case 4 upper bound (`Section \ref{case4}`)**: for odd `q` and `χ(-1) = -1`, every
`t`-intersecting subset `S ⊆ GL₂(F)` (`1 ≤ t ≤ q - 1`) satisfies
`|S| ≤ |GL₂(F)| / (k * ℓ * (q + 1))`. -/
theorem card_le_case4 {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ} (hneg : χ (-1) = -1)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ Fintype.card F - 1)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1)
    {S : Set (GL (Fin 2) F)} (hS : IsIntersectingFamily ρ t S) :
    S.ncard ≤ Fintype.card (GL (Fin 2) F) /
      (minDvdThreshold (Fintype.card F) t * charImgCard F K χ * (Fintype.card F + 1)) := by
  classical
  obtain ⟨ω, ε, r, hω, hε, hωε, hr_sq, hns⟩ := exists_gl2C4_data (F := F) (K := K) hodd
  let k := minDvdThreshold (Fintype.card F) t
  have hk_pos : 0 < k := minDvdThreshold_pos _ _ ht1 ht2
  have hk_le : k ≤ Fintype.card F - 1 := minDvdThreshold_le _ _ ht2
  let w := case4Weight ω hω ε hr_sq hns χ k
  have hW : groupDiffMatrix w ∈ (derangementCayley ρ t).weightedAdjSet := by
    rw [derangementCayley_def]
    exact groupDiffMatrix_mem_weightedAdjSet_mulCayley_of_conjInvariant
      (isSymmGroupWeight_case4Weight hodd ω hω ε hr_sq hns χ k)
      (case4Weight_one ω hω ε hr_sq hns χ k) (case4Weight_conj ω hω ε hr_sq hns χ k)
      fun _ hg ↦ lt_of_not_ge (mt (case4Weight_eq_zero_of_le_eta hodd
        (even_charImgCard_of_apply_neg_one hneg) ht1 hω hε hωε hr_sq hns hψ hchar) hg)
  let d : ℕ := k * charImgCard F K χ * (Fintype.card F + 1)
  have hd_pos : 0 < d := mul_pos (mul_pos hk_pos (charImgCard_pos χ)) (Nat.succ_pos _)
  have hreg : ∀ j : GL (Fin 2) F, ∑ i : GL (Fin 2) F, groupDiffMatrix w i j = (d : ℝ) - 1 :=
    fun j ↦ by
      rw [sum_groupDiffMatrix_left w j,
        sum_case4Weight_eq hodd hneg hk_pos hk_le hω hε hωε hr_sq hns]
      dsimp only [d]; push_cast; rfl
  have hS_indep : (derangementCayley ρ t).IsIndepSet (S.toFinset : Set (GL (Fin 2) F)) := by
    simpa only [Set.coe_toFinset] using isIndepSet_derangementCayley_of_isIntersectingFamily hS
  have hbound := card_le_div_of_isIndepSet_of_weightedAdjSet hW (Nat.cast_pos.mpr hd_pos) hreg
    (spectrum_real_groupDiffMatrix_case4Weight_subset_Ici hodd hneg hk_pos hk_le
      hω hε hωε hr_sq hns)
    hS_indep
  rw [← Set.ncard_eq_toFinset_card'] at hbound
  exact ncard_le_div_of_real_le_div hd_pos hbound

end Case4Bounds

end Papers.arxiv_2610_38472
