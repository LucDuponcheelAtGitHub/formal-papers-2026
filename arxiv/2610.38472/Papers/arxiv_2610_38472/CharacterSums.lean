module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaqi Liao, "EKR Results for Cuspidal
Representations of GL_2(q)" ("EKR Results for Some Cuspidal Representations"),
arXiv:2610.38472 (v3), https://arxiv.org/abs/2610.38472. Original paper copyright (c) 2026
Jiaqi Liao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_38472.CuspidalCharParams

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.RingTheory.IntegralDomain
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom

/-!
# Discrete-Log Character Sums and Cyclic Correlation Bounds

This module formalizes the finite-field character sums, divisor threshold `k`, difference-pair set
`U_x`, and cyclic correlation parameter `σ_α` from Section 3.3 (`Remarks 3.6–3.8`) of
`arXiv:2610.38472v3`:

1. **Discrete-log character sums (`Remarks 3.6–3.7`)**:
   closed-form evaluations of `∑ z, α(N_{K/F}(z))` and `∑ z, λ(z)` over `z ∈ Kˣ` constrained by
   `log_ω z ≡ ℓ (mod 2ℓ)` or `ℓ ∤ log_ω z`.
2. **Divisor threshold `k`, difference-pair set `U_x`, and correlation sum (`Remark 3.8`)**:
   `minDvdThreshold q t` (`min {k' ≥ t | k' ∣ q - 1}`), `diffPairSet ε k x`,
   `sigmaVal ε k α` (`0 ≤ σ_α ≤ k`, `σ_1 = k`), and the character correlation identity
   `sum_card_diffPairSet_mul`.

## Main declarations

* `Papers.arxiv_2610_38472.sum_units_char_eq_propInd`,
  `Papers.arxiv_2610_38472.sum_log_eq_mod_two_mul`,
  `Papers.arxiv_2610_38472.sum_log_not_dvd`,
  `Papers.arxiv_2610_38472.sum_cuspidal_log_eq_mod_two_mul`,
  `Papers.arxiv_2610_38472.sum_cuspidal_log_not_dvd`.
* `Papers.arxiv_2610_38472.minDvdThreshold`, `Papers.arxiv_2610_38472.diffPairSet`,
  `Papers.arxiv_2610_38472.card_diffPairSet_inv`,
  `Papers.arxiv_2610_38472.sigmaVal`, `Papers.arxiv_2610_38472.sigmaVal_nonneg`,
  `Papers.arxiv_2610_38472.sigmaVal_one`, `Papers.arxiv_2610_38472.sigmaVal_le`,
  `Papers.arxiv_2610_38472.sum_card_diffPairSet_mul`.

## Source correspondence

Corresponds to `EKR06.tex` (`arXiv:2610.38472v3`):
* Section 3.3, Remark 3.6: `sum_log_eq_mod_two_mul`, `sum_log_not_dvd`.
* Section 3.3, Remark 3.7: `sum_cuspidal_log_eq_mod_two_mul`, `sum_cuspidal_log_not_dvd`.
* Section 3.3, Remark 3.8: `sigmaVal`, `diffPairSet`, `sum_card_diffPairSet_mul`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2610_38472

/-! ### 1. Discrete-Log Character Sums (`Remarks 3.6–3.7`) -/

section CharacterSumsBase

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Orthogonality sum of a multiplicative character `α : Fˣ →* ℂˣ` over `Fˣ`. -/
theorem sum_units_char_eq_propInd (α : Fˣ →* ℂˣ) :
    ∑ x : Fˣ, (α x : ℂ) = ((Fintype.card F : ℂ) - 1) * propInd ℂ (α = 1) := by
  by_cases h : α = 1
  · subst h
    rw [propInd_of_true _ rfl, mul_one]
    simp [Fintype.card_units, Nat.cast_sub Fintype.card_pos]
  · rw [propInd_of_false _ h, mul_zero]
    have hne : (Units.coeHom ℂ).comp α ≠ 1 := fun hc ↦ h <| MonoidHom.ext fun x ↦
      Units.ext (by simpa using DFunLike.congr_fun hc x)
    exact sum_hom_units_eq_zero ((Units.coeHom ℂ).comp α) hne

end CharacterSumsBase

section CharacterSumsHelpers

private lemma sum_fin_pow_eq_propInd {n : ℕ} (u : ℂˣ) (hu : u ^ n = 1) :
    ∑ i : Fin n, (u : ℂ) ^ i.val = (n : ℂ) * propInd ℂ (u = 1) := by
  by_cases h1 : u = 1
  · subst h1; simp
  · rw [propInd_of_false _ h1, mul_zero, Fin.sum_univ_eq_sum_range]
    have hgeom := geom_sum_mul (u : ℂ) n
    have hu1 : (u : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr fun heq ↦ h1 (Units.ext heq)
    have hpow : (u : ℂ) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
    rw [hpow, sub_self, mul_eq_zero] at hgeom
    exact hgeom.resolve_right hu1

private lemma zpow_pow_comm_unit (u : ℂˣ) (k : ℤ) (n : ℕ) : (u ^ k) ^ n = (u ^ n) ^ k := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

variable {F K : Type*} [Field F] [Fintype F]
  [Field K] [Fintype K] [DecidableEq K] [Algebra F K] [Algebra.IsQuadraticExtension F K]

omit [Fintype K] [DecidableEq K] [Algebra.IsQuadraticExtension F K] in
private lemma two_mul_charImgCard_mul_half (hodd : Odd (Fintype.card F)) (χ : Kˣ →* ℂˣ) :
    2 * charImgCard F K χ * (charKerCard F K χ * (Fintype.card F + 1) / 2) =
      Fintype.card F ^ 2 - 1 := by
  let ℓ := charImgCard F K χ
  let m := charKerCard F K χ
  let N := m * (Fintype.card F + 1) / 2
  have hℓm : ℓ * m = Fintype.card F - 1 := charImgCard_mul_charKerCard χ
  have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have h2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ h1
  have hq_sq : Fintype.card F ^ 2 - 1 = ℓ * m * (Fintype.card F + 1) := by
    zify [h1, h2]
    have : (ℓ : ℤ) * m = Fintype.card F - 1 := by exact_mod_cast hℓm
    nlinarith
  have h2_q1 : 2 ∣ Fintype.card F + 1 := by obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
  have h2N : 2 * N = m * (Fintype.card F + 1) :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right h2_q1 m)
  calc 2 * ℓ * N = ℓ * (2 * N) := by ring
    _ = ℓ * (m * (Fintype.card F + 1)) := by rw [h2N]
    _ = Fintype.card F ^ 2 - 1 := by rw [hq_sq]; ring

private lemma filter_cyclicLog_mod_two_mul_eq {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (hodd : Odd (Fintype.card F)) (χ : Kˣ →* ℂˣ) :
    Finset.univ.filter (fun z : Kˣ ↦
        TauCeti.cyclicLog ω hω z % (2 * charImgCard F K χ) = charImgCard F K χ) =
      Finset.image
        (fun i : Fin (charKerCard F K χ * (Fintype.card F + 1) / 2) ↦
          ω ^ (charImgCard F K χ * (2 * i.val + 1)))
        Finset.univ := by
  set ℓ := charImgCard F K χ
  set m := charKerCard F K χ
  set N := m * (Fintype.card F + 1) / 2
  have hℓ_pos : 0 < ℓ := charImgCard_pos χ
  have hN_card : 2 * ℓ * N = Fintype.card F ^ 2 - 1 := two_mul_charImgCard_mul_half hodd χ
  have hord_ω : orderOf ω = Fintype.card F ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hω, Nat.card_units, natCard_quadratic_eq_sq F K]
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hmod
    have hlt := TauCeti.cyclicLog_lt ω hω z
    rw [hord_ω, ← hN_card] at hlt
    have hdiv_ℓ : ℓ ∣ TauCeti.cyclicLog ω hω z := by
      apply Nat.dvd_of_mod_eq_zero
      have hm0 := Nat.mod_mod_of_dvd (TauCeti.cyclicLog ω hω z) (dvd_mul_left ℓ 2)
      rw [hmod, Nat.mod_self] at hm0
      exact hm0.symm
    obtain ⟨j, hj⟩ := hdiv_ℓ
    have hj_odd : j % 2 = 1 := by
      have hmod' : ℓ * j % (ℓ * 2) = ℓ := by rwa [hj, mul_comm 2 ℓ] at hmod
      rw [Nat.mul_mod_mul_left] at hmod'
      by_cases h0 : j % 2 = 0
      · exfalso; rw [h0, mul_zero] at hmod'; omega
      · omega
    have hj_lt : j < 2 * N := by
      rw [hj, mul_comm 2 ℓ, mul_assoc] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    refine ⟨⟨j / 2, by omega⟩, ?_⟩
    rw [show 2 * (j / 2) + 1 = j by omega, ← hj, TauCeti.pow_cyclicLog]
  · rintro ⟨i, rfl⟩
    rw [TauCeti.cyclicLog_pow, hord_ω, ← hN_card]
    have hlt : ℓ * (2 * i.val + 1) < 2 * ℓ * N := by
      have hi : 2 * i.val + 1 < 2 * N := by have := i.isLt; omega
      calc ℓ * (2 * i.val + 1) < ℓ * (2 * N) := Nat.mul_lt_mul_of_pos_left hi hℓ_pos
        _ = 2 * ℓ * N := by ring
    rw [Nat.mod_eq_of_lt hlt, show ℓ * (2 * i.val + 1) = (2 * ℓ) * i.val + ℓ by ring,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : ℓ < 2 * ℓ)]

private lemma pow_hom_eq_one_iff {G : Type*} [CommGroup G] {g : G}
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (φ : G →* ℂˣ) (d : ℕ) :
    φ (g ^ d) = 1 ↔ φ ^ d = 1 := by
  constructor
  · intro h
    ext x
    obtain ⟨k, rfl⟩ := hg x
    simp only [MonoidHom.pow_apply, MonoidHom.one_apply, Units.val_one]
    have hpow : (φ (g ^ k)) ^ d = 1 := by
      rw [map_zpow, zpow_pow_comm_unit, ← map_pow, h, one_zpow]
    rw [hpow, Units.val_one]
  · intro h
    rw [map_pow]
    exact DFunLike.congr_fun h g

omit [Fintype K] [DecidableEq K] in
private lemma injOn_pow_mod_two_mul {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (hodd : Odd (Fintype.card F)) (χ : Kˣ →* ℂˣ)
    {i j : Fin (charKerCard F K χ * (Fintype.card F + 1) / 2)}
    (hij : ω ^ (charImgCard F K χ * (2 * i.val + 1)) =
      ω ^ (charImgCard F K χ * (2 * j.val + 1))) : i = j := by
  have : Finite K := Module.finite_of_finite F
  let ℓ := charImgCard F K χ
  let m := charKerCard F K χ
  let N := m * (Fintype.card F + 1) / 2
  have hℓ_pos : 0 < ℓ := charImgCard_pos χ
  have hN_card : 2 * ℓ * N = Fintype.card F ^ 2 - 1 := two_mul_charImgCard_mul_half hodd χ
  have hord_ω : orderOf ω = Fintype.card F ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hω, Nat.card_units, natCard_quadratic_eq_sq F K]
  have hi_lt : ℓ * (2 * i.val + 1) < 2 * ℓ * N := by
    have hi : 2 * i.val + 1 < 2 * N := by have := i.isLt; dsimp only [N, m]; omega
    calc ℓ * (2 * i.val + 1) < ℓ * (2 * N) := Nat.mul_lt_mul_of_pos_left hi hℓ_pos
      _ = 2 * ℓ * N := by ring
  have hj_lt : ℓ * (2 * j.val + 1) < 2 * ℓ * N := by
    have hj : 2 * j.val + 1 < 2 * N := by have := j.isLt; dsimp only [N, m]; omega
    calc ℓ * (2 * j.val + 1) < ℓ * (2 * N) := Nat.mul_lt_mul_of_pos_left hj hℓ_pos
      _ = 2 * ℓ * N := by ring
  have hmod := congrArg (TauCeti.cyclicLog ω hω) hij
  have hmod_lhs : TauCeti.cyclicLog ω hω (ω ^ (ℓ * (2 * i.val + 1))) = ℓ * (2 * i.val + 1) := by
    rw [TauCeti.cyclicLog_pow, hord_ω, ← hN_card, Nat.mod_eq_of_lt hi_lt]
  have hmod_rhs : TauCeti.cyclicLog ω hω (ω ^ (ℓ * (2 * j.val + 1))) = ℓ * (2 * j.val + 1) := by
    rw [TauCeti.cyclicLog_pow, hord_ω, ← hN_card, Nat.mod_eq_of_lt hj_lt]
  change TauCeti.cyclicLog ω hω (ω ^ (ℓ * (2 * i.val + 1))) =
    TauCeti.cyclicLog ω hω (ω ^ (ℓ * (2 * j.val + 1))) at hmod
  rw [hmod_lhs, hmod_rhs] at hmod
  exact Fin.ext (by have := Nat.eq_of_mul_eq_mul_left hℓ_pos hmod; omega)

omit [Fintype K] [DecidableEq K] [Algebra.IsQuadraticExtension F K] in
private lemma charImgCard_mul_charKerCard_mul_succ (χ : Kˣ →* ℂˣ) :
    Fintype.card F ^ 2 - 1 =
      charImgCard F K χ * (charKerCard F K χ * (Fintype.card F + 1)) := by
  have hℓm : charImgCard F K χ * charKerCard F K χ = Fintype.card F - 1 :=
    charImgCard_mul_charKerCard χ
  have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have h2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ h1
  zify [h1, h2]
  have : (charImgCard F K χ : ℤ) * charKerCard F K χ = Fintype.card F - 1 := by exact_mod_cast hℓm
  nlinarith

private lemma filter_cyclicLog_dvd_eq {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    (χ : Kˣ →* ℂˣ) :
    Finset.univ.filter (fun z : Kˣ ↦ charImgCard F K χ ∣ TauCeti.cyclicLog ω hω z) =
      Finset.image
        (fun i : Fin (charKerCard F K χ * (Fintype.card F + 1)) ↦
          ω ^ (charImgCard F K χ * i.val))
        Finset.univ := by
  let ℓ := charImgCard F K χ
  let M := charKerCard F K χ * (Fintype.card F + 1)
  have hℓ_pos : 0 < ℓ := charImgCard_pos χ
  have hq_sq : Fintype.card F ^ 2 - 1 = ℓ * M := charImgCard_mul_charKerCard_mul_succ χ
  have hord_ω : orderOf ω = Fintype.card F ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hω, Nat.card_units, natCard_quadratic_eq_sq F K]
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨i, hi⟩
    have hlt := TauCeti.cyclicLog_lt ω hω z
    rw [hord_ω, hq_sq, hi] at hlt
    exact ⟨⟨i, Nat.lt_of_mul_lt_mul_left hlt⟩, by rw [← hi, TauCeti.pow_cyclicLog]⟩
  · rintro ⟨i, rfl⟩
    rw [TauCeti.cyclicLog_pow, hord_ω, hq_sq,
      Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left i.isLt hℓ_pos)]
    exact dvd_mul_right _ _

omit [Fintype K] [DecidableEq K] in
private lemma injOn_pow_dvd {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω) (χ : Kˣ →* ℂˣ)
    {i j : Fin (charKerCard F K χ * (Fintype.card F + 1))}
    (hij : ω ^ (charImgCard F K χ * i.val) = ω ^ (charImgCard F K χ * j.val)) : i = j := by
  have : Finite K := Module.finite_of_finite F
  let ℓ := charImgCard F K χ
  let M := charKerCard F K χ * (Fintype.card F + 1)
  have hℓ_pos : 0 < ℓ := charImgCard_pos χ
  have hq_sq : Fintype.card F ^ 2 - 1 = ℓ * M := charImgCard_mul_charKerCard_mul_succ χ
  have hord_ω : orderOf ω = Fintype.card F ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hω, Nat.card_units, natCard_quadratic_eq_sq F K]
  have hmod := congrArg (TauCeti.cyclicLog ω hω) hij
  have hmod_lhs : TauCeti.cyclicLog ω hω (ω ^ (ℓ * i.val)) = ℓ * i.val := by
    rw [TauCeti.cyclicLog_pow, hord_ω, hq_sq,
      Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left i.isLt hℓ_pos)]
  have hmod_rhs : TauCeti.cyclicLog ω hω (ω ^ (ℓ * j.val)) = ℓ * j.val := by
    rw [TauCeti.cyclicLog_pow, hord_ω, hq_sq,
      Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left j.isLt hℓ_pos)]
  change TauCeti.cyclicLog ω hω (ω ^ (ℓ * i.val)) =
    TauCeti.cyclicLog ω hω (ω ^ (ℓ * j.val)) at hmod
  rw [hmod_lhs, hmod_rhs] at hmod
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hℓ_pos hmod)

omit [Fintype K] [DecidableEq K] in
private lemma normUnits_gen_eq {ω : Kˣ} {ε : Fˣ}
    (hωε : Units.map (algebraMap F K : F →* K) ε = ω ^ (Fintype.card F + 1)) :
    TauCeti.Algebra.normUnits F ω = ε := by
  apply Units.ext
  apply (algebraMap F K).injective
  rw [TauCeti.Algebra.coe_normUnits, algebraMap_norm_eq_pow_succ, ← Units.val_pow_eq_pow_val,
    ← hωε]
  rfl

/-- For odd `q` and odd `m`, summing `α(N_{K/F}(z))` over `z ∈ Kˣ` with
`log_ω z ≡ ℓ (mod 2ℓ)` gives `(m(q + 1) / 2) * 1[α ^ ℓ = 1]`. -/
theorem sum_log_eq_mod_two_mul (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ}
    (hm_odd : Odd (charKerCard F K χ))
    {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    (hωε : Units.map (algebraMap F K : F →* K) ε = ω ^ (Fintype.card F + 1))
    (α : Fˣ →* ℂˣ) :
    ∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦
        TauCeti.cyclicLog ω hω z % (2 * charImgCard F K χ) = charImgCard F K χ),
      (α (TauCeti.Algebra.normUnits F z) : ℂ) =
      ((charKerCard F K χ * (Fintype.card F + 1) / 2 : ℕ) : ℂ) *
        propInd ℂ (α ^ charImgCard F K χ = 1) := by
  let ℓ := charImgCard F K χ
  let m := charKerCard F K χ
  let N := m * (Fintype.card F + 1) / 2
  have hℓm : ℓ * m = Fintype.card F - 1 := charImgCard_mul_charKerCard χ
  have h2_q1 : 2 ∣ Fintype.card F + 1 := by obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
  have h2N : 2 * N = m * (Fintype.card F + 1) :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right h2_q1 m)
  have hnorm_ω : TauCeti.Algebra.normUnits F ω = ε := normUnits_gen_eq hωε
  rw [filter_cyclicLog_mod_two_mul_eq hω hodd χ,
    Finset.sum_image (fun i _ j _ hij ↦ injOn_pow_mod_two_mul hω hodd χ hij)]
  have hterm : ∀ i : Fin N,
      (α (TauCeti.Algebra.normUnits F (ω ^ (ℓ * (2 * i.val + 1)))) : ℂ) =
        (α (ε ^ ℓ) : ℂ) * ((α (ε ^ (2 * ℓ)) : ℂ) ^ i.val) := fun i ↦ by
    have hexp : TauCeti.Algebra.normUnits F (ω ^ (ℓ * (2 * i.val + 1))) =
        (ε ^ ℓ) * (ε ^ (2 * ℓ)) ^ i.val := by
      rw [map_pow, hnorm_ω, show ℓ * (2 * i.val + 1) = ℓ + (2 * ℓ) * i.val by ring, pow_add,
        pow_mul]
    rw [hexp, MonoidHom.map_mul, Units.val_mul, map_pow α (ε ^ (2 * ℓ)), Units.val_pow_eq_pow_val]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum]
  have hu_pow : (α (ε ^ (2 * ℓ))) ^ N = 1 := by
    have hord_ε : orderOf ε = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hε, Nat.card_units, Nat.card_eq_fintype_card]
    have hdvd : Fintype.card F - 1 ∣ 2 * ℓ * N := by
      rw [← hℓm]
      exact ⟨Fintype.card F + 1, by rw [mul_assoc 2 ℓ N, mul_left_comm 2 ℓ N, h2N]; ring⟩
    rw [← map_pow, ← pow_mul]
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, pow_mul, ← hord_ε, pow_orderOf_eq_one, one_pow, map_one]
  rw [sum_fin_pow_eq_propInd (α (ε ^ (2 * ℓ))) hu_pow]
  have hiff : α (ε ^ (2 * ℓ)) = 1 ↔ α ^ ℓ = 1 := by
    have hord_αℓ : α (ε ^ ℓ) ^ m = 1 := by
      have hord_ε : orderOf ε = Fintype.card F - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hε, Nat.card_units, Nat.card_eq_fintype_card]
      rw [← map_pow, ← pow_mul, hℓm, ← hord_ε, pow_orderOf_eq_one, map_one]
    have heq : α (ε ^ (2 * ℓ)) = (α (ε ^ ℓ)) ^ 2 := by rw [← map_pow, ← pow_mul, mul_comm]
    rw [heq, ← pow_hom_eq_one_iff hε α ℓ]
    constructor
    · intro hsq
      have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr
        (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hm_odd))
      have hdvd2 : orderOf (α (ε ^ ℓ)) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hsq
      have hdvdm : orderOf (α (ε ^ ℓ)) ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hord_αℓ
      have hg := Nat.dvd_gcd hdvd2 hdvdm
      rwa [hcop, Nat.dvd_one, orderOf_eq_one_iff] at hg
    · intro h1; rw [h1, one_pow]
  rw [propInd_iff hiff]
  by_cases h : α ^ ℓ = 1
  · have h1 : (α (ε ^ ℓ) : ℂ) = 1 := by
      rw [(pow_hom_eq_one_iff hε α ℓ).mpr h, Units.val_one]
    rw [propInd_of_true _ h, h1, one_mul]
  · rw [propInd_of_false _ h, mul_zero, mul_zero]

/-- Summing `α(N_{K/F}(z))` over `z ∈ Kˣ` with `ℓ ∤ log_ω z` gives
`m(q + 1)(ℓ · 1[α = 1] - 1[α ^ ℓ = 1])`. -/
theorem sum_log_not_dvd (χ : Kˣ →* ℂˣ) {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    (hωε : Units.map (algebraMap F K : F →* K) ε = ω ^ (Fintype.card F + 1))
    (α : Fˣ →* ℂˣ) :
    ∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦ ¬ charImgCard F K χ ∣ TauCeti.cyclicLog ω hω z),
      (α (TauCeti.Algebra.normUnits F z) : ℂ) =
      (charKerCard F K χ : ℂ) * (Fintype.card F + 1) *
        ((charImgCard F K χ : ℂ) * propInd ℂ (α = 1) -
          propInd ℂ (α ^ charImgCard F K χ = 1)) := by
  classical
  let ℓ := charImgCard F K χ
  let m := charKerCard F K χ
  let M := m * (Fintype.card F + 1)
  have hℓm : ℓ * m = Fintype.card F - 1 := charImgCard_mul_charKerCard χ
  have hnorm_ω : TauCeti.Algebra.normUnits F ω = ε := normUnits_gen_eq hωε
  have hsplit : (∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦ ¬ ℓ ∣ TauCeti.cyclicLog ω hω z),
      (α (TauCeti.Algebra.normUnits F z) : ℂ)) =
      (∑ z : Kˣ, (α (TauCeti.Algebra.normUnits F z) : ℂ)) -
      (∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦ ℓ ∣ TauCeti.cyclicLog ω hω z),
        (α (TauCeti.Algebra.normUnits F z) : ℂ)) := by
    have hadd := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun z : Kˣ ↦ ℓ ∣ TauCeti.cyclicLog ω hω z)
      (fun z ↦ (α (TauCeti.Algebra.normUnits F z) : ℂ))
    exact eq_sub_of_add_eq' hadd
  have hsurj : Function.Surjective (TauCeti.Algebra.normUnits F : Kˣ →* Fˣ) := by
    intro a
    obtain ⟨u, hu⟩ := FiniteField.unitsMap_norm_surjective F K a
    exact ⟨u, Units.ext (by rw [TauCeti.Algebra.coe_normUnits]; exact congrArg Units.val hu)⟩
  have htot : (∑ z : Kˣ, (α (TauCeti.Algebra.normUnits F z) : ℂ)) =
      ((Fintype.card F : ℂ) + 1) * ∑ x : Fˣ, (α x : ℂ) := by
    have hfib : ∀ x : Fˣ,
        (Finset.univ.filter (fun z : Kˣ ↦ TauCeti.Algebra.normUnits F z = x)).card =
          Fintype.card F + 1 := by
      intro x
      obtain ⟨z₀, rfl⟩ := hsurj x
      have heq : Finset.univ.filter
            (fun z : Kˣ ↦ TauCeti.Algebra.normUnits F z = TauCeti.Algebra.normUnits F z₀) =
          Finset.image (fun y : unitCircleSubgroup F K ↦ y.1 * z₀) Finset.univ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Subtype.exists,
          mem_unitCircleSubgroup_iff, pow_card_add_one_eq_one_iff_normUnits_eq_one]
        constructor
        · intro hz
          refine ⟨z * z₀⁻¹, ?_, inv_mul_cancel_right z z₀⟩
          rw [map_mul, map_inv, hz, mul_inv_cancel]
        · rintro ⟨y, hy, rfl⟩
          rw [map_mul, hy, one_mul]
      rw [heq, Finset.card_image_of_injective _ (fun a b hab ↦ Subtype.ext (mul_right_cancel hab)),
        Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_unitCircleSubgroup]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := TauCeti.Algebra.normUnits F) (fun _ _ ↦ Finset.mem_univ _)]
    have hterm : ∀ x : Fˣ,
        (∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦ TauCeti.Algebra.normUnits F z = x),
          (α (TauCeti.Algebra.normUnits F z) : ℂ)) =
          ((Fintype.card F : ℂ) + 1) * (α x : ℂ) := by
      intro x
      rw [Finset.sum_congr rfl (fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]),
        Finset.sum_const, hfib x, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    simp_rw [hterm, ← Finset.mul_sum]
  have hsub : (∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦ ℓ ∣ TauCeti.cyclicLog ω hω z),
      (α (TauCeti.Algebra.normUnits F z) : ℂ)) =
      (M : ℂ) * propInd ℂ (α ^ ℓ = 1) := by
    rw [filter_cyclicLog_dvd_eq hω χ,
      Finset.sum_image (fun i _ j _ hij ↦ injOn_pow_dvd hω χ hij)]
    have hterm : ∀ i : Fin M, (α (TauCeti.Algebra.normUnits F (ω ^ (ℓ * i.val))) : ℂ) =
        (α (ε ^ ℓ) : ℂ) ^ i.val := fun i ↦ by
      have hexp : TauCeti.Algebra.normUnits F (ω ^ (ℓ * i.val)) = (ε ^ ℓ) ^ i.val := by
        rw [map_pow, hnorm_ω, pow_mul]
      rw [hexp, MonoidHom.map_pow, Units.val_pow_eq_pow_val]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    have hu_pow : (α (ε ^ ℓ)) ^ M = 1 := by
      have hord_ε : orderOf ε = Fintype.card F - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hε, Nat.card_units, Nat.card_eq_fintype_card]
      rw [← map_pow, ← pow_mul]
      have hdvd : Fintype.card F - 1 ∣ ℓ * M := by
        rw [← hℓm]; exact ⟨Fintype.card F + 1, by dsimp only [M]; ring⟩
      obtain ⟨t, ht⟩ := hdvd
      rw [ht, pow_mul, ← hord_ε, pow_orderOf_eq_one, one_pow, map_one]
    rw [sum_fin_pow_eq_propInd (α (ε ^ ℓ)) hu_pow, propInd_iff (pow_hom_eq_one_iff hε α ℓ)]
  rw [hsplit, htot, sum_units_char_eq_propInd α, hsub]
  have hqm1 : (Fintype.card F : ℂ) - 1 = (ℓ : ℂ) * (m : ℂ) := by
    rw [← Nat.cast_one, ← Nat.cast_sub Fintype.card_pos, ← hℓm, Nat.cast_mul]
  have hMc : (M : ℂ) = (m : ℂ) * (Fintype.card F + 1 : ℂ) := by
    dsimp only [M]; push_cast; ring
  rw [hqm1, hMc]
  ring

/-- For odd `q` and cuspidal `lam : Kˣ →* ℂˣ` (`lam ^ q ≠ lam`), summing `lam(z)` over
`log_ω z ≡ ℓ (mod 2ℓ)` gives `-(m(q + 1) / 2) * 1[lam ^ (2ℓ) = 1]`. -/
theorem sum_cuspidal_log_eq_mod_two_mul (hodd : Odd (Fintype.card F)) (χ : Kˣ →* ℂˣ)
    {lam : Kˣ →* ℂˣ} (hlam : lam.comp (powMonoidHom (Fintype.card F)) ≠ lam)
    {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω) :
    ∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦
        TauCeti.cyclicLog ω hω z % (2 * charImgCard F K χ) = charImgCard F K χ), (lam z : ℂ) =
      -(((charKerCard F K χ * (Fintype.card F + 1) / 2 : ℕ) : ℂ) *
        propInd ℂ (lam ^ (2 * charImgCard F K χ) = 1)) := by
  let ℓ := charImgCard F K χ
  let m := charKerCard F K χ
  let N := m * (Fintype.card F + 1) / 2
  have hℓm : ℓ * m = Fintype.card F - 1 := charImgCard_mul_charKerCard χ
  have hN_card : 2 * ℓ * N = Fintype.card F ^ 2 - 1 := two_mul_charImgCard_mul_half hodd χ
  have hord_ω : orderOf ω = Fintype.card F ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hω, Nat.card_units, natCard_quadratic_eq_sq F K]
  have hlam_ℓ_ne : lam ^ ℓ ≠ 1 := by
    intro h; apply hlam; ext z
    simp only [MonoidHom.comp_apply, powMonoidHom_apply]
    have hq_eq : z ^ Fintype.card F = z ^ (Fintype.card F - 1) * z := by
      rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
    have hz1 : lam (z ^ (Fintype.card F - 1)) = 1 := by
      have hℓz : (lam z) ^ ℓ = 1 := by simpa [MonoidHom.pow_apply] using DFunLike.congr_fun h z
      rw [map_pow, ← hℓm, pow_mul, hℓz, one_pow]
    rw [hq_eq, map_mul, hz1, one_mul]
  rw [filter_cyclicLog_mod_two_mul_eq hω hodd χ,
    Finset.sum_image (fun i _ j _ hij ↦ injOn_pow_mod_two_mul hω hodd χ hij)]
  have hterm : ∀ i : Fin N, (lam (ω ^ (ℓ * (2 * i.val + 1))) : ℂ) =
      (lam (ω ^ ℓ) : ℂ) * ((lam (ω ^ (2 * ℓ)) : ℂ) ^ i.val) := fun i ↦ by
    have hexp : ω ^ (ℓ * (2 * i.val + 1)) = (ω ^ ℓ) * (ω ^ (2 * ℓ)) ^ i.val := by
      rw [show ℓ * (2 * i.val + 1) = ℓ + (2 * ℓ) * i.val by ring, pow_add, pow_mul]
    rw [hexp, MonoidHom.map_mul, Units.val_mul, map_pow lam (ω ^ (2 * ℓ)), Units.val_pow_eq_pow_val]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum]
  have hu_pow : (lam (ω ^ (2 * ℓ))) ^ N = 1 := by
    rw [← map_pow, ← pow_mul, hN_card, ← hord_ω, pow_orderOf_eq_one, map_one]
  have hiff := pow_hom_eq_one_iff hω lam (2 * ℓ)
  rw [sum_fin_pow_eq_propInd (lam (ω ^ (2 * ℓ))) hu_pow, propInd_iff hiff]
  by_cases h2ℓ : lam ^ (2 * ℓ) = 1
  · have hωℓ_sq : ((lam (ω ^ ℓ) : ℂ)) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, ← pow_mul, mul_comm ℓ 2,
        hiff.mpr h2ℓ, Units.val_one]
    have hωℓ_ne : (lam (ω ^ ℓ) : ℂ) ≠ 1 := by
      intro h1
      exact hlam_ℓ_ne ((pow_hom_eq_one_iff hω lam ℓ).mp (Units.ext h1))
    have hm1 : (lam (ω ^ ℓ) : ℂ) = -1 := (sq_eq_one_iff.mp hωℓ_sq).resolve_left hωℓ_ne
    rw [propInd_of_true _ h2ℓ, hm1]
    ring
  · rw [propInd_of_false _ h2ℓ, mul_zero, mul_zero, neg_zero]

/-- For cuspidal `lam : Kˣ →* ℂˣ` (`lam ^ q ≠ lam`), summing `lam(z)` over `ℓ ∤ log_ω z` gives
`0`. -/
theorem sum_cuspidal_log_not_dvd (χ : Kˣ →* ℂˣ)
    {lam : Kˣ →* ℂˣ} (hlam : lam.comp (powMonoidHom (Fintype.card F)) ≠ lam)
    {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω) :
    ∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦ ¬ charImgCard F K χ ∣ TauCeti.cyclicLog ω hω z),
      (lam z : ℂ) = 0 := by
  let ℓ := charImgCard F K χ
  let m := charKerCard F K χ
  let M := m * (Fintype.card F + 1)
  have hℓm : ℓ * m = Fintype.card F - 1 := charImgCard_mul_charKerCard χ
  have hq_sq : Fintype.card F ^ 2 - 1 = ℓ * M := charImgCard_mul_charKerCard_mul_succ χ
  have hord_ω : orderOf ω = Fintype.card F ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hω, Nat.card_units, natCard_quadratic_eq_sq F K]
  have hlam_ne : (Units.coeHom ℂ).comp lam ≠ 1 := fun h ↦ hlam <| MonoidHom.ext fun z ↦ by
    have hz1 : lam z = 1 := Units.ext (by simpa using DFunLike.congr_fun h z)
    simp [hz1]
  have hlam_ℓ_ne : lam ^ ℓ ≠ 1 := by
    intro h; apply hlam; ext z
    simp only [MonoidHom.comp_apply, powMonoidHom_apply]
    have hq_eq : z ^ Fintype.card F = z ^ (Fintype.card F - 1) * z := by
      rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
    have hz1 : lam (z ^ (Fintype.card F - 1)) = 1 := by
      have hℓz : (lam z) ^ ℓ = 1 := by simpa [MonoidHom.pow_apply] using DFunLike.congr_fun h z
      rw [map_pow, ← hℓm, pow_mul, hℓz, one_pow]
    rw [hq_eq, map_mul, hz1, one_mul]
  have htot : (∑ z : Kˣ, (lam z : ℂ)) = 0 := sum_hom_units_eq_zero _ hlam_ne
  have hsub : (∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦ ℓ ∣ TauCeti.cyclicLog ω hω z),
      (lam z : ℂ)) = 0 := by
    rw [filter_cyclicLog_dvd_eq hω χ,
      Finset.sum_image (fun i _ j _ hij ↦ injOn_pow_dvd hω χ hij)]
    have hterm : ∀ i : Fin M, (lam (ω ^ (ℓ * i.val)) : ℂ) = (lam (ω ^ ℓ) : ℂ) ^ i.val := fun i ↦ by
      rw [pow_mul, map_pow, Units.val_pow_eq_pow_val]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    have hu_pow : (lam (ω ^ ℓ)) ^ M = 1 := by
      rw [← map_pow, ← pow_mul, ← hq_sq, ← hord_ω, pow_orderOf_eq_one, map_one]
    have hne1 : lam (ω ^ ℓ) ≠ 1 :=
      mt (pow_hom_eq_one_iff hω lam ℓ).mp hlam_ℓ_ne
    rw [sum_fin_pow_eq_propInd (lam (ω ^ ℓ)) hu_pow, propInd_of_false _ hne1, mul_zero]
  have hadd := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun z : Kˣ ↦ ℓ ∣ TauCeti.cyclicLog ω hω z) (fun z ↦ (lam z : ℂ))
  rw [htot, hsub, zero_add] at hadd
  exact hadd

end CharacterSumsHelpers

/-! ### 2. Divisor Threshold `k`, Pair Set `U_x`, and Correlation Sum (`Remark 3.8`) -/

section DivThreshold

/-- Minimum divisor threshold `k := min {k' ≥ t | k' ∣ q - 1}`. -/
noncomputable def minDvdThreshold (q t : ℕ) : ℕ :=
  sInf {k' : ℕ | t ≤ k' ∧ k' ∣ q - 1}

/-- Definitional expansion of `minDvdThreshold`. -/
theorem minDvdThreshold_def (q t : ℕ) :
    minDvdThreshold q t = sInf {k' : ℕ | t ≤ k' ∧ k' ∣ q - 1} := by
  rw [minDvdThreshold]

/-- When `t ≤ q - 1`, `minDvdThreshold q t` satisfies `t ≤ k` and `k ∣ q - 1`. -/
theorem minDvdThreshold_mem (q t : ℕ) (ht : t ≤ q - 1) :
    t ≤ minDvdThreshold q t ∧ minDvdThreshold q t ∣ q - 1 := by
  rw [minDvdThreshold_def]
  exact Nat.sInf_mem (s := {k' : ℕ | t ≤ k' ∧ k' ∣ q - 1}) ⟨q - 1, ht, dvd_refl _⟩

/-- `0 < minDvdThreshold q t` whenever `1 ≤ t` and `t ≤ q - 1`. -/
theorem minDvdThreshold_pos (q t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ q - 1) :
    0 < minDvdThreshold q t :=
  lt_of_lt_of_le ht1 (minDvdThreshold_mem q t ht2).1

/-- `minDvdThreshold q t ≤ q - 1` whenever `t ≤ q - 1`. -/
theorem minDvdThreshold_le (q t : ℕ) (ht : t ≤ q - 1) :
    minDvdThreshold q t ≤ q - 1 := by
  rw [minDvdThreshold_def]
  exact Nat.sInf_le ⟨ht, dvd_refl (q - 1)⟩

/-- Minimality of `minDvdThreshold`: any divisor `d ∣ q - 1` strictly below `minDvdThreshold q t`
satisfies `d < t`. -/
theorem lt_of_dvd_of_lt_minDvdThreshold {q t d : ℕ} (hd : d ∣ q - 1)
    (hlt : d < minDvdThreshold q t) : d < t := by
  rw [minDvdThreshold_def] at hlt
  by_contra! ht
  exact hlt.not_ge (Nat.sInf_le ⟨ht, hd⟩)

end DivThreshold

section DiffPairAndSigmaDefs

variable {F : Type*} [Field F]

/-- Difference-pair set `U_x := {(i, j) ∈ Fin k × Fin k | i ≠ j ∧ ε ^ (i - j) = x}`. -/
noncomputable def diffPairSet (ε : Fˣ) (k : ℕ) (x : Fˣ) : Finset (Fin k × Fin k) := by
  classical
  exact Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2 ∧ ε ^ ((p.1 : ℤ) - p.2) = x

/-- Membership in `diffPairSet ε k x`. -/
@[simp, grind =]
theorem mem_diffPairSet_iff {ε : Fˣ} {k : ℕ} {x : Fˣ} {p : Fin k × Fin k} :
    p ∈ diffPairSet ε k x ↔ p.1 ≠ p.2 ∧ ε ^ ((p.1 : ℤ) - p.2) = x := by
  classical
  simp [diffPairSet]

/-- Swapping coordinates gives `(diffPairSet ε k x⁻¹).card = (diffPairSet ε k x).card`. -/
theorem card_diffPairSet_inv (ε : Fˣ) (k : ℕ) (x : Fˣ) :
    (diffPairSet ε k x⁻¹).card = (diffPairSet ε k x).card := by
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun a _ b _ h ↦ ?_)
    (fun p hp ↦ ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩)
  · rw [mem_diffPairSet_iff] at hp ⊢
    refine ⟨hp.1.symm, ?_⟩
    rw [show ((p.2 : ℤ) - p.1) = -((p.1 : ℤ) - p.2) by ring, zpow_neg, hp.2, inv_inv]
  · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · rw [mem_diffPairSet_iff] at hp ⊢
    refine ⟨hp.1.symm, ?_⟩
    rw [show ((p.2 : ℤ) - p.1) = -((p.1 : ℤ) - p.2) by ring, zpow_neg, hp.2]

/-- Cyclic character-correlation scalar `σ_α := k⁻¹ * ‖∑ i : Fin k, α(ε) ^ i‖ ^ 2`. -/
noncomputable def sigmaVal (ε : Fˣ) (k : ℕ) (α : Fˣ →* ℂˣ) : ℝ :=
  (k : ℝ)⁻¹ * ‖∑ i : Fin k, (α ε : ℂ) ^ i.val‖ ^ 2

/-- Definitional expansion of `sigmaVal`. -/
theorem sigmaVal_def (ε : Fˣ) (k : ℕ) (α : Fˣ →* ℂˣ) :
    sigmaVal ε k α = (k : ℝ)⁻¹ * ‖∑ i : Fin k, (α ε : ℂ) ^ i.val‖ ^ 2 := by
  rw [sigmaVal]

/-- `0 ≤ sigmaVal ε k α`. -/
theorem sigmaVal_nonneg (ε : Fˣ) (k : ℕ) (α : Fˣ →* ℂˣ) : 0 ≤ sigmaVal ε k α := by
  rw [sigmaVal_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)

/-- `sigmaVal ε k 1 = k` for `0 < k`. -/
@[simp]
theorem sigmaVal_one (ε : Fˣ) {k : ℕ} (hk : 0 < k) : sigmaVal ε k 1 = k := by
  rw [sigmaVal_def]
  simp only [MonoidHom.one_apply, Units.val_one, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [sq, ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]

end DiffPairAndSigmaDefs

section SigmaValLe

/-- Upper bound `sigmaVal ε k α ≤ k`. -/
theorem sigmaVal_le {F : Type*} [Field F] [Finite F] (ε : Fˣ) (k : ℕ) (α : Fˣ →* ℂˣ) :
    sigmaVal ε k α ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [sigmaVal_def]
  have hnrm : ‖(α ε : ℂ)‖ = 1 := by
    have hpow : (α ε : ℂ) ^ orderOf ε = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
    exact Complex.norm_eq_one_of_pow_eq_one hpow (orderOf_pos ε).ne'
  have hle : ‖∑ i : Fin k, (α ε : ℂ) ^ i.val‖ ≤ k := by
    calc ‖∑ i : Fin k, (α ε : ℂ) ^ i.val‖
        ≤ ∑ i : Fin k, ‖(α ε : ℂ) ^ i.val‖ := norm_sum_le _ _
      _ = ∑ _i : Fin k, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_pow, hnrm, one_pow]
      _ = k := by simp
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [sigmaVal_def, inv_mul_le_iff₀ hk_pos]
  nlinarith [norm_nonneg (∑ i : Fin k, (α ε : ℂ) ^ i.val)]

end SigmaValLe

section CorrelationSum

variable {F : Type*} [Field F] [Fintype F]

/-- Correlation character sum: for `0 < k ≤ q - 1` and a generator `ε` of `Fˣ`,
`∑_{x ≠ y} |U_{x/y}| α(x) β(y) = k (q - 1) (σ_α - 1) 1[α * β = 1]`. -/
theorem sum_card_diffPairSet_mul [DecidableEq F] {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {k : ℕ} (hk : 0 < k) (hk_le : k ≤ Fintype.card F - 1) (α β : Fˣ →* ℂˣ) :
    ∑ p ∈ (Finset.univ : Finset (Fˣ × Fˣ)).filter (fun p ↦ p.1 ≠ p.2),
        ((diffPairSet ε k (p.1 / p.2)).card : ℂ) * (α p.1 : ℂ) * (β p.2 : ℂ) =
      (k : ℂ) * ((Fintype.card F : ℂ) - 1) * ((sigmaVal ε k α : ℂ) - 1) *
        propInd ℂ (α * β = 1) := by
  have hord_ε : orderOf ε = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hε, Nat.card_units, Nat.card_eq_fintype_card]
  have he_bij : ∑ p ∈ (Finset.univ : Finset (Fˣ × Fˣ)).filter (fun p ↦ p.1 ≠ p.2),
        ((diffPairSet ε k (p.1 / p.2)).card : ℂ) * (α p.1 : ℂ) * (β p.2 : ℂ) =
      (∑ r ∈ Finset.univ.filter (fun r : Fˣ ↦ r ≠ 1),
        ((diffPairSet ε k r).card : ℂ) * (α r : ℂ)) * (∑ y : Fˣ, ((α * β) y : ℂ)) := by
    have heqv : (Finset.univ : Finset (Fˣ × Fˣ)).filter (fun p ↦ p.1 ≠ p.2) =
        (Finset.univ.filter (fun r : Fˣ ↦ r ≠ 1) ×ˢ Finset.univ).image
          (fun p : Fˣ × Fˣ ↦ (p.1 * p.2, p.2)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, and_true]
      constructor
      · intro hxy
        exact ⟨(x / y, y), div_ne_one.mpr hxy, Prod.ext (div_mul_cancel x y) rfl⟩
      · rintro ⟨⟨r, y'⟩, hr, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
        simpa using hr
    rw [heqv, Finset.sum_image (by
      rintro ⟨r₁, y₁⟩ _ ⟨r₂, y₂⟩ _ h
      obtain ⟨h1, rfl⟩ := Prod.ext_iff.mp h
      exact Prod.ext (mul_right_cancel h1) rfl), Finset.sum_product]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [mul_div_cancel_right, map_mul, MonoidHom.mul_apply, Units.val_mul]
    ring
  rw [he_bij, sum_units_char_eq_propInd (α * β)]
  have hinner : (∑ r ∈ Finset.univ.filter (fun r : Fˣ ↦ r ≠ 1),
      ((diffPairSet ε k r).card : ℂ) * (α r : ℂ)) =
      (k : ℂ) * ((sigmaVal ε k α : ℂ) - 1) := by
    have hpow_ne : ∀ p : Fin k × Fin k, p.1 ≠ p.2 → ε ^ ((p.1 : ℤ) - p.2) ≠ 1 := by
      intro ⟨i, j⟩ hij h1
      rw [← orderOf_dvd_iff_zpow_eq_one, hord_ε] at h1
      have hdvd_nat : Fintype.card F - 1 ∣ Int.natAbs ((i : ℤ) - j) := by
        simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h1
      have hlt : Int.natAbs ((i : ℤ) - j) < Fintype.card F - 1 := by
        have := i.isLt; have := j.isLt; omega
      have hzero : Int.natAbs ((i : ℤ) - j) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_nat hlt
      have hsub0 : (i : ℤ) - j = 0 := Int.natAbs_eq_zero.mp hzero
      have hval : (i : ℕ) = (j : ℕ) := by omega
      exact hij (Fin.ext hval)
    have hsum_pairs : (∑ r ∈ Finset.univ.filter (fun r : Fˣ ↦ r ≠ 1),
        ((diffPairSet ε k r).card : ℂ) * (α r : ℂ)) =
        ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 ≠ p.2),
          (α (ε ^ ((p.1 : ℤ) - p.2)) : ℂ) := by
      have hLHS : ∀ r : Fˣ, ((diffPairSet ε k r).card : ℂ) * (α r : ℂ) =
          ∑ p ∈ diffPairSet ε k r, (α (ε ^ ((p.1 : ℤ) - p.2)) : ℂ) := fun r ↦ by
        rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(mem_diffPairSet_iff.mp hp).2]),
          Finset.sum_const, nsmul_eq_mul]
      simp_rw [hLHS]
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_diffPairSet_iff]
        exact ⟨fun ⟨_, _, hne, _⟩ ↦ hne, fun hne ↦ ⟨_, hpow_ne p hne, hne, rfl⟩⟩
      · intro r₁ _ r₂ _ h12
        exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦
          h12 ((mem_diffPairSet_iff.mp hp1).2.symm.trans (mem_diffPairSet_iff.mp hp2).2)
    rw [hsum_pairs]
    have hfull : (∑ p : Fin k × Fin k, (α (ε ^ ((p.1 : ℤ) - p.2)) : ℂ)) =
        (∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 ≠ p.2),
          (α (ε ^ ((p.1 : ℤ) - p.2)) : ℂ)) + k := by
      have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k × Fin k))
        (fun p ↦ p.1 ≠ p.2) (fun p ↦ (α (ε ^ ((p.1 : ℤ) - p.2)) : ℂ))
      have hdiag : (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ ¬ p.1 ≠ p.2) =
          Finset.image (fun i : Fin k ↦ (i, i)) Finset.univ := by
        ext ⟨i, j⟩; simp [eq_comm]
      rw [hdiag, Finset.sum_image (fun a _ b _ h ↦ congrArg Prod.fst h)] at hadd
      simp only [sub_self, zpow_zero, map_one, Units.val_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one] at hadd
      exact hadd.symm
    have hprod : (∑ p : Fin k × Fin k, (α (ε ^ ((p.1 : ℤ) - p.2)) : ℂ)) =
        (k : ℂ) * (sigmaVal ε k α : ℂ) := by
      have hconj : ∀ i : Fin k, (α (ε ^ (-(i : ℤ))) : ℂ) = starRingEnd ℂ ((α ε : ℂ) ^ i.val) := by
        intro i
        have hnrm : ‖(α ε : ℂ)‖ = 1 := by
          have hpow : (α ε : ℂ) ^ orderOf ε = 1 := by
            rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
          exact Complex.norm_eq_one_of_pow_eq_one hpow (orderOf_pos ε).ne'
        have hinv : ((α ε : ℂ))⁻¹ = starRingEnd ℂ (α ε : ℂ) := Complex.inv_eq_conj hnrm
        rw [zpow_neg, zpow_natCast, map_inv, map_pow, Units.val_inv_eq_inv_val,
          Units.val_pow_eq_pow_val, ← inv_pow, hinv, ← map_pow]
      have hterm : ∀ i j : Fin k, (α (ε ^ ((i : ℤ) - j)) : ℂ) =
          (α ε : ℂ) ^ i.val * starRingEnd ℂ ((α ε : ℂ) ^ j.val) := fun i j ↦ by
        rw [sub_eq_add_neg, zpow_add, map_mul, Units.val_mul, zpow_natCast, map_pow,
          Units.val_pow_eq_pow_val, hconj j]
      rw [Fintype.sum_prod_type]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      rw [sigmaVal_def]
      push_cast
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      field_simp [hk_ne]
    rw [hprod] at hfull
    have hsub := eq_sub_of_add_eq hfull.symm
    rw [hsub]
    ring
  rw [hinner]
  ring

end CorrelationSum

end Papers.arxiv_2610_38472
