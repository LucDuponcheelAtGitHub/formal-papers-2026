module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Diaz, Pascal Normanyo, "Dirichlet
   Series and Asymptotics for Generalized Legendre Factorials", arXiv:2603.13720 (v2),
   https://arxiv.org/abs/2603.13720v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Papers.arxiv_2603_13720.LaurentResidue

import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.Analysis.Calculus.DSlope
import PaperLib.NumberTheory.ClassFieldHecke.HeckeZeroExplicit
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeZetaAux
import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P2.RayClassB61
import PaperLib.NumberTheory.LSeries.DirichletEta.LandauPositivity
import TauCeti.NumberTheory.LFunctions.Hecke.Primitive

/-!
# Zero-Free Region, Exceptional Real Zero, and Exceptional Residue for `D_{K,f,S}(s)`

This module establishes the classical zero-free region, logarithmic-derivative bounds, and
exceptional real simple zero extraction for `dedekindZetaC K` and `dedekindZetaSC K S`, together
with the simple-pole Laurent expansion of `dirichletSeriesDCont K S f c u * (x^u / u)` at an
exceptional zero `β₁`, needed for Section 1 (`thm:main`) of Diaz–Normanyo, *Dirichlet Series and
Stirling-Type Asymptotics for Generalized Legendre Factorials* (`arXiv:2603.13720v2`), using
standard Lean axioms.

## Main declarations

* `dedekindZetaC_classical_zfr_and_logDeriv` and `dedekindZetaSC_zfr_and_logDeriv`:
  universe-polymorphic classical zero-free region and `logDeriv` bounds `≪ (log |Im s|)²` for
  `dedekindZetaC K` and `dedekindZetaSC K S`.
* `excZero`, `excZero_spec`, and `excZero_rat`: canonical extraction of a possible exceptional
  real simple zero `β₁ ∈ (1 / 2, 1)` of `dedekindZetaC K` via Weiss's zero-free region, with
  `excZero ℚ = none`.
* `constExc`, `constExc_pos`, `ofReal_constExc`, and
  `tendsto_dirichletSeriesDCont_mul_cpow_div_sub_exc`: the positive exceptional-zero residue
  constant and simple-pole Laurent expansion of `dirichletSeriesDCont K S f c u * (x^u / u)` at
  `u = β₁`.

## Source correspondence

* Section 1 and Section 5 (`thm:main` and exceptional-zero remark):
  `dedekindZetaC_classical_zfr_and_logDeriv`, `dedekindZetaSC_zfr_and_logDeriv`, `excZero`,
  `excZero_spec`, `constExc`, `tendsto_dirichletSeriesDCont_mul_cpow_div_sub_exc`.
-/

public section

namespace Papers.arxiv_2603_13720

open Complex Filter MeasureTheory Set
open scoped BigOperators NumberField Topology

private lemma two_le_absNorm_real {K : Type*} [Field K] [NumberField K]
    (P : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (2 : ℝ) ≤ Ideal.absNorm P.asIdeal := by
  exact_mod_cast two_le_absNorm_prime P

/-! ### 1. Classical zero-free region and `logDeriv` bounds via `Shrink.{0}` -/

private lemma heckeLFunctionC_primitive_one_eq (K : Type) [Field K] [NumberField K] :
    TauCeti.LFunctions.heckeLFunctionC
        (1 : TauCeti.LFunctions.PrimitiveRayClassCharacter K).character =
      TauCeti.LFunctions.dedekindZetaC K := by
  rw [TauCeti.LFunctions.PrimitiveRayClassCharacter.character_one,
    TauCeti.LFunctions.heckeLFunctionC_def, TauCeti.LFunctions.dedekindZetaC_def,
    TauCeti.GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one_modulus_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
  congr 1
  funext s
  exact (TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K s).symm

/-- Universe-polymorphic classical zero-free region and `O((log |Im s|)²)` logarithmic-derivative
bound for `TauCeti.LFunctions.dedekindZetaC K`. -/
theorem dedekindZetaC_classical_zfr_and_logDeriv (K : Type*) [Field K] [NumberField K] :
    ∃ (A B C_ld T₁ : ℝ), 0 < A ∧ 1 ≤ B ∧ 0 < C_ld ∧ 2 ≤ T₁ ∧ A / Real.log (3 * B) ≤ 1 / 2 ∧
      (∀ s : ℂ, 1 - A / Real.log (B * (|s.im| + 3)) < s.re → 2 ≤ |s.im| →
        TauCeti.LFunctions.dedekindZetaC K s ≠ 0) ∧
      (∀ s : ℂ, T₁ ≤ |s.im| →
        1 - (1 / 2) * (A / Real.log (B * (|s.im| + 3))) ≤ s.re →
        ‖logDeriv (TauCeti.LFunctions.dedekindZetaC K) s‖ ≤ C_ld * (Real.log |s.im|) ^ 2) := by
  let _ : Small.{0} K := small_of_injective (Module.finBasis ℚ K).repr.injective
  let K₀ : Type := Shrink.{0} K
  let eK : K₀ ≃ₐ[ℚ] K := Shrink.algEquiv.{0} ℚ K
  let _ : NumberField K₀ :=
    { to_charZero := RingHom.charZero eK.toRingHom
      to_finiteDimensional := Module.Finite.equiv eK.symm.toLinearEquiv }
  have hzeta : TauCeti.LFunctions.dedekindZetaC K₀ = TauCeti.LFunctions.dedekindZetaC K :=
    TauCeti.LFunctions.dedekindZetaC_eq_of_ringEquiv eK.toRingEquiv
  obtain ⟨A₁, B₁, hA₁, hB₁, hsm₁, hzf₁⟩ :=
    TauCeti.LFunctions.exists_classical_zeroFreeProfile_primitiveRayClass
      (1 : TauCeti.LFunctions.PrimitiveRayClassCharacter K₀)
  obtain ⟨A₂, B₂, hA₂, hB₂, _, hld₂⟩ :=
    TauCeti.LFunctions.norm_logDeriv_heckeLFunctionC_le_log_sq
      (1 : TauCeti.LFunctions.PrimitiveRayClassCharacter K₀)
  obtain ⟨C_ld, hC_ld, T₁, hT₁, hbd⟩ := hld₂ (α := 1 / 2) (by norm_num) (by norm_num)
  have heq_one := heckeLFunctionC_primitive_one_eq K₀
  let A : ℝ := min A₁ A₂
  let B : ℝ := max B₁ B₂
  have hA : 0 < A := lt_min hA₁ hA₂
  have hB : 1 ≤ B := hB₁.trans (le_max_left _ _)
  have hlog3B₁ : 0 < Real.log (3 * B₁) := Real.log_pos (by linarith)
  have hlog3B : Real.log (3 * B₁) ≤ Real.log (3 * B) :=
    Real.log_le_log (by linarith) (by gcongr; exact le_max_left _ _)
  have hsm : A / Real.log (3 * B) ≤ 1 / 2 :=
    (div_le_div₀ hA₁.le (min_le_left _ _) hlog3B₁ hlog3B).trans hsm₁
  refine ⟨A, B, C_ld, T₁, hA, hB, hC_ld, hT₁, hsm, fun s hre him ↦ ?_, fun s him hre ↦ ?_⟩
  · have hlog₁ : 0 < Real.log (B₁ * (|s.im| + 3)) :=
      Real.log_pos (by nlinarith [abs_nonneg s.im])
    have hlog_le : Real.log (B₁ * (|s.im| + 3)) ≤ Real.log (B * (|s.im| + 3)) :=
      Real.log_le_log (by positivity) (by gcongr; exact le_max_left _ _)
    have hdiv : A / Real.log (B * (|s.im| + 3)) ≤ A₁ / Real.log (B₁ * (|s.im| + 3)) :=
      div_le_div₀ hA₁.le (min_le_left _ _) hlog₁ hlog_le
    rw [← hzeta, ← heq_one]
    exact hzf₁ s (by linarith) him
  · have hlog₂ : 0 < Real.log (B₂ * (|s.im| + 3)) :=
      Real.log_pos (by nlinarith [abs_nonneg s.im])
    have hlog_le : Real.log (B₂ * (|s.im| + 3)) ≤ Real.log (B * (|s.im| + 3)) :=
      Real.log_le_log (by positivity) (by gcongr; exact le_max_right _ _)
    have hdiv : A / Real.log (B * (|s.im| + 3)) ≤ A₂ / Real.log (B₂ * (|s.im| + 3)) :=
      div_le_div₀ hA₂.le (min_le_right _ _) hlog₂ hlog_le
    rw [← hzeta, ← heq_one]
    exact hbd s him (by linarith)

/-- On `0 < s.re`, the `S`-deleted Dedekind zeta function `dedekindZetaSC K S` vanishes if and
only if `TauCeti.LFunctions.dedekindZetaC K` vanishes. -/
theorem dedekindZetaSC_eq_zero_iff_of_re_pos (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {s : ℂ} (hs : 0 < s.re) :
    dedekindZetaSC K S s = 0 ↔ TauCeti.LFunctions.dedekindZetaC K s = 0 := by
  have hprod : ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) ≠ 0 :=
    TauCeti.prod_one_sub_absNorm_cpow_neg_ne_zero S hs
  rw [dedekindZetaSC_def, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hprod, fun h ↦ Or.inl h⟩

private lemma norm_logDeriv_eulerFactor_le {K : Type*} [Field K] [NumberField K]
    (P : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖logDeriv (fun z : ℂ ↦ 1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z)) s‖ ≤
      Real.log (Ideal.absNorm P.asIdeal) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rw [P.logDeriv_one_sub_absNorm_cpow_neg, ← Complex.natCast_log, norm_div]
  have hN2 : (2 : ℝ) ≤ Ideal.absNorm P.asIdeal := two_le_absNorm_real P
  have hNpos : (0 : ℝ) < Ideal.absNorm P.asIdeal := by linarith
  have hnum : ‖(Real.log (Ideal.absNorm P.asIdeal) : ℂ)‖ = Real.log (Ideal.absNorm P.asIdeal) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
  have hpow_ge : (1 : ℝ) ≤ ‖(Ideal.absNorm P.asIdeal : ℂ) ^ s‖ := by
    rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hNpos)]
    exact Real.one_le_rpow (by linarith) (by linarith)
  have hsub_ge : 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      ‖1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ := by
    have hnorm : ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hNpos), Complex.neg_re]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
        (Real.rpow_le_rpow_of_nonpos two_pos hN2 (by norm_num))
    have htri := norm_sub_norm_le (1 : ℂ) ((Ideal.absNorm P.asIdeal : ℂ) ^ (-s))
    rw [norm_one] at htri
    linarith
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num : -(1 / 2 : ℝ) < 0)
    linarith
  have hfac_eq : (Ideal.absNorm P.asIdeal : ℂ) ^ s - 1 =
      (Ideal.absNorm P.asIdeal : ℂ) ^ s * (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) := by
    rw [mul_sub, mul_one, ← Complex.cpow_add _ _ P.natCast_absNorm_ne_zero, add_neg_cancel,
      Complex.cpow_zero]
  have hden_le : 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖(Ideal.absNorm P.asIdeal : ℂ) ^ s - 1‖ := by
    rw [hfac_eq, norm_mul]
    calc 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) := (one_mul _).symm
      _ ≤ ‖(Ideal.absNorm P.asIdeal : ℂ) ^ s‖ *
            ‖1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ :=
          mul_le_mul hpow_ge hsub_ge hden_pos.le (norm_nonneg _)
  rw [hnum]
  exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden_pos hden_le

/-- Transfer of the classical zero-free region and `O((log |Im s|)²)` logarithmic-derivative bound
to `dedekindZetaSC K S`. -/
theorem dedekindZetaSC_zfr_and_logDeriv (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    ∃ (A B C_ld T₁ : ℝ), 0 < A ∧ 1 ≤ B ∧ 0 < C_ld ∧ 2 ≤ T₁ ∧ A / Real.log (3 * B) ≤ 1 / 2 ∧
      (∀ s : ℂ, 1 - A / Real.log (B * (|s.im| + 3)) < s.re → 2 ≤ |s.im| →
        dedekindZetaSC K S s ≠ 0) ∧
      (∀ s : ℂ, T₁ ≤ |s.im| →
        1 - (1 / 2) * (A / Real.log (B * (|s.im| + 3))) ≤ s.re →
        ‖logDeriv (dedekindZetaSC K S) s‖ ≤ C_ld * (Real.log |s.im|) ^ 2) := by
  obtain ⟨A, B, C_ld, T₁, hA, hB, hC_ld, hT₁, hsm, hzf, hld⟩ :=
    dedekindZetaC_classical_zfr_and_logDeriv K
  let C_S : ℝ := ∑ P ∈ S, Real.log (Ideal.absNorm P.asIdeal) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num : -(1 / 2 : ℝ) < 0)
    linarith
  have hCS_nn : 0 ≤ C_S := Finset.sum_nonneg fun P _ ↦
    div_nonneg (Real.log_nonneg (by linarith [two_le_absNorm_real P])) hden_pos.le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_ld' : ℝ := C_ld + C_S / (Real.log 2) ^ 2
  have hη_le_half (t : ℝ) : A / Real.log (B * (|t| + 3)) ≤ 1 / 2 := by
    have hlog3B : 0 < Real.log (3 * B) := Real.log_pos (by linarith)
    have hlog_le : Real.log (3 * B) ≤ Real.log (B * (|t| + 3)) :=
      Real.log_le_log (by linarith) (by nlinarith [abs_nonneg t])
    exact (div_le_div_of_nonneg_left hA.le hlog3B hlog_le).trans hsm
  refine ⟨A, B, C_ld', T₁, hA, hB, by positivity, hT₁, hsm, fun s hre him ↦ ?_,
    fun s him hre ↦ ?_⟩
  · have hs_pos : 0 < s.re := by linarith [hη_le_half s.im]
    rw [Ne, dedekindZetaSC_eq_zero_iff_of_re_pos K S hs_pos]
    exact hzf s hre him
  · have him2 : 2 ≤ |s.im| := hT₁.trans him
    have hη_pos : 0 < A / Real.log (B * (|s.im| + 3)) :=
      div_pos hA (Real.log_pos (by nlinarith [abs_nonneg s.im]))
    have hs_half : (1 / 2 : ℝ) ≤ s.re := by linarith [hη_le_half s.im]
    have hs1 : s ≠ 1 := fun h ↦ by subst h; simp at him2; linarith
    have hζ_ne : TauCeti.LFunctions.dedekindZetaC K s ≠ 0 := hzf s (by linarith) him2
    have hζ_diff : DifferentiableAt ℂ (TauCeti.LFunctions.dedekindZetaC K) s :=
      (TauCeti.LFunctions.heckeContinuation_and_zeroExplicit_corollaries.{_, 0}.1 K
        s hs1).differentiableAt
    have hprod_ne : ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) ≠ 0 :=
      TauCeti.prod_one_sub_absNorm_cpow_neg_ne_zero S (by linarith)
    have hprod_diff : DifferentiableAt ℂ
        (fun z ↦ ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))) s :=
      (Differentiable.fun_finsetProd fun P _ ↦
        (differentiable_id.neg.const_cpow (Or.inl P.natCast_absNorm_ne_zero)).const_sub
          1).differentiableAt
    have hld_sc : logDeriv (dedekindZetaSC K S) s =
        logDeriv (TauCeti.LFunctions.dedekindZetaC K) s +
          logDeriv (fun z ↦ ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))) s := by
      have heq : dedekindZetaSC K S = fun z ↦
          TauCeti.LFunctions.dedekindZetaC K z *
            ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z)) := funext (dedekindZetaSC_def K S)
      rw [heq]
      exact logDeriv_fun_mul s hζ_ne hprod_ne hζ_diff hprod_diff
    have hld_prod :
        logDeriv (fun z ↦ ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))) s =
          ∑ P ∈ S, logDeriv (fun z ↦ 1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z)) s :=
      logDeriv_fun_prod (fun P hP ↦ Finset.prod_ne_zero_iff.mp hprod_ne P hP) fun P _ ↦
        (differentiableAt_id.neg.const_cpow (Or.inl P.natCast_absNorm_ne_zero)).const_sub 1
    have hnorm_prod :
        ‖logDeriv (fun z ↦ ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))) s‖ ≤ C_S := by
      rw [hld_prod]
      exact (norm_sum_le S _).trans
        (Finset.sum_le_sum fun P _ ↦ norm_logDeriv_eulerFactor_le P hs_half)
    have hlog2_le : (Real.log 2) ^ 2 ≤ (Real.log |s.im|) ^ 2 :=
      pow_le_pow_left₀ hlog2_pos.le (Real.log_le_log zero_lt_two him2) 2
    have hCS_le : C_S ≤ (C_S / (Real.log 2) ^ 2) * (Real.log |s.im|) ^ 2 := by
      calc C_S = (C_S / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 := by
            field_simp [hlog2_pos.ne']
        _ ≤ (C_S / (Real.log 2) ^ 2) * (Real.log |s.im|) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog2_le (by positivity)
    rw [hld_sc]
    calc ‖logDeriv (TauCeti.LFunctions.dedekindZetaC K) s +
            logDeriv (fun z ↦ ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))) s‖
        ≤ ‖logDeriv (TauCeti.LFunctions.dedekindZetaC K) s‖ +
            ‖logDeriv (fun z ↦ ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))) s‖ :=
          norm_add_le _ _
      _ ≤ C_ld * (Real.log |s.im|) ^ 2 + (C_S / (Real.log 2) ^ 2) * (Real.log |s.im|) ^ 2 :=
          add_le_add (hld s him hre) (hnorm_prod.trans hCS_le)
      _ = C_ld' * (Real.log |s.im|) ^ 2 := by dsimp [C_ld']; ring

/-! ### 2. Exceptional real zero `excZero` and simple-pole residue `constExc` -/

private lemma conductor_zfr_le_finrank_mul {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D)
    {c' : ℝ} (hc' : 0 ≤ c') {t : ℝ} (ht : 0 ≤ t) :
    (c' / (1 + (n : ℝ) * Real.log n)) / Real.log ((D : ℝ) * (t + 3) ^ n) ≤
      c' / Real.log (((D * n ^ n : ℕ) : ℝ) * (t + 3) ^ n) := by
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hpow : (3 : ℝ) ≤ (t + 3) ^ n :=
    (by linarith : (3 : ℝ) ≤ (t + 3) ^ 1).trans (pow_le_pow_right₀ (by linarith) hn)
  have hA3 : (3 : ℝ) ≤ (D : ℝ) * (t + 3) ^ n := by nlinarith
  have hlogA1 : 1 ≤ Real.log ((D : ℝ) * (t + 3) ^ n) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_d9.le.trans (by linarith : (2.7182818286 : ℝ) ≤ (D : ℝ) * (t + 3) ^ n))
  have hlog_nn : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hn1)
  have hlogM_le : Real.log (((D * n ^ n : ℕ) : ℝ) * (t + 3) ^ n) ≤
      (1 + (n : ℝ) * Real.log n) * Real.log ((D : ℝ) * (t + 3) ^ n) := by
    rw [Nat.cast_mul, Nat.cast_pow,
      show ((D : ℝ) * (n : ℝ) ^ n) * (t + 3) ^ n = ((D : ℝ) * (t + 3) ^ n) * (n : ℝ) ^ n by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    nlinarith
  have hlogM_pos : 0 < Real.log (((D * n ^ n : ℕ) : ℝ) * (t + 3) ^ n) := by
    refine Real.log_pos ?_
    have hpow_n : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ hn1
    push_cast
    nlinarith
  rw [div_div]
  exact div_le_div_of_nonneg_left hc' hlogM_pos hlogM_le

private theorem exists_excZero (K : Type*) [Field K] [NumberField K] :
    ∃ exc : Option ℝ,
      (∀ β₁ : ℝ, exc = some β₁ →
        1 / 2 < β₁ ∧ β₁ < 1 ∧
          TauCeti.LFunctions.dedekindZetaC K (β₁ : ℂ) = 0 ∧
          deriv (TauCeti.LFunctions.dedekindZetaC K) (β₁ : ℂ) ≠ 0) ∧
      ∃ c_W > (0 : ℝ), ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
        TauCeti.LFunctions.dedekindZetaC K ρ = 0 →
        (exc ≠ some ρ.re ∨ ρ.im ≠ 0) →
        c_W / Real.log (((NumberField.discr K).natAbs : ℝ) *
          (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re := by
  let _ : Small.{0} K := small_of_injective (Module.finBasis ℚ K).repr.injective
  let K₀ : Type := Shrink.{0} K
  let eK : K₀ ≃ₐ[ℚ] K := Shrink.algEquiv.{0} ℚ K
  let _ : NumberField K₀ :=
    { to_charZero := RingHom.charZero eK.toRingHom
      to_finiteDimensional := Module.Finite.equiv eK.symm.toLinearEquiv }
  have hfin : Module.finrank ℚ K₀ = Module.finrank ℚ K := eK.toLinearEquiv.finrank_eq
  have hdiscr : (NumberField.discr K₀).natAbs = (NumberField.discr K).natAbs :=
    congrArg Int.natAbs (NumberField.discr_eq_discr_of_algEquiv K₀ eK)
  have hzeta : TauCeti.LFunctions.dedekindZetaC K₀ = TauCeti.LFunctions.dedekindZetaC K :=
    TauCeti.LFunctions.dedekindZetaC_eq_of_ringEquiv eK.toRingEquiv
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hc0_pos : 0 < (1 / 2 : ℝ) * Real.log 3 := by positivity
  obtain ⟨c', hc', hc'_cap, _, _, hW⟩ :=
    TauCeti.LFunctions.heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.2.2.2.2.2.2.2.2.1
      hc0_pos
  let 𝔪 := TauCeti.GlobalNumberFields.Modulus.one K₀
  obtain ⟨exc, hexc, hzfr⟩ := hW K₀ 𝔪
  set n : ℕ := Module.finrank ℚ K
  set D : ℕ := (NumberField.discr K).natAbs
  have hn_pos : 1 ≤ n := Module.finrank_pos
  have hD_pos : 1 ≤ D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hcond_eq : TauCeti.LFunctions.modulusAnalyticConductor K₀ 𝔪 = D * n ^ n := by
    rw [TauCeti.LFunctions.modulusAnalyticConductor_def,
      TauCeti.GlobalNumberFields.Modulus.one_finitePart, Ideal.absNorm_top, mul_one, hdiscr, hfin]
  have hn_log_nn : 0 ≤ (n : ℝ) * Real.log n :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.mpr hn_pos))
  let c_W : ℝ := c' / (1 + (n : ℝ) * Real.log n)
  have hcW : 0 < c_W := div_pos hc' (by linarith)
  have hlog_comp (t : ℝ) (ht : 0 ≤ t) :
      c_W / Real.log ((D : ℝ) * (t + 3) ^ n) ≤
        c' / Real.log ((TauCeti.LFunctions.modulusAnalyticConductor K₀ 𝔪 : ℝ) *
          (t + 3) ^ Module.finrank ℚ K₀) := by
    rw [hcond_eq, hfin]
    exact conductor_zfr_le_finrank_mul hn_pos hD_pos hc'.le ht
  have hray_one : TauCeti.LFunctions.rayClassHeckeL
      (1 : TauCeti.GlobalNumberFields.RayClassCharacter 𝔪) =
      TauCeti.LFunctions.dedekindZetaC K := by
    rw [TauCeti.LFunctions.rayClassHeckeL_one, hzeta]
  cases exc with
  | none =>
    refine ⟨none, (fun _ h ↦ by cases h),
      c_W, hcW, fun ρ hρ0 hρ1 hρz _ ↦ ?_⟩
    have hstrip := (TauCeti.LFunctions.mem_criticalStrip_iff ρ).mpr ⟨hρ0, hρ1⟩
    have hz1 : TauCeti.LFunctions.rayClassHeckeL
        (1 : TauCeti.GlobalNumberFields.RayClassCharacter 𝔪) ρ = 0 := by
      simpa [hray_one] using hρz
    exact (hlog_comp |ρ.im| (abs_nonneg ρ.im)).trans
      (hzfr 1 ρ hstrip hz1 (Or.inl (fun h ↦ by cases h)))
  | some p =>
    rcases p with ⟨χ₁, β₁⟩
    by_cases hχ₁ : χ₁ = 1
    · subst hχ₁
      obtain ⟨_, _, hβ₁_lt, hβ₁_z, hβ₁_d⟩ := hexc 1 β₁ rfl
      have hhalf : 1 / 2 < β₁ := by
        have hM3 : (3 : ℝ) ≤ (TauCeti.LFunctions.modulusAnalyticConductor K₀ 𝔪 : ℝ) *
            (3 : ℝ) ^ Module.finrank ℚ K₀ := by
          have hQ1 : (1 : ℝ) ≤ TauCeti.LFunctions.modulusAnalyticConductor K₀ 𝔪 :=
            Nat.one_le_cast.mpr (TauCeti.LFunctions.one_le_modulusAnalyticConductor K₀ 𝔪)
          have hp3 : (3 : ℝ) ≤ (3 : ℝ) ^ Module.finrank ℚ K₀ :=
            le_self_pow₀ (by norm_num) Module.finrank_pos.ne'
          nlinarith
        have hcap : c' / Real.log ((TauCeti.LFunctions.modulusAnalyticConductor K₀ 𝔪 : ℝ) *
            (3 : ℝ) ^ Module.finrank ℚ K₀) ≤ 1 / 2 := by
          calc c' / Real.log ((TauCeti.LFunctions.modulusAnalyticConductor K₀ 𝔪 : ℝ) *
                (3 : ℝ) ^ Module.finrank ℚ K₀)
              ≤ ((1 / 2 : ℝ) * Real.log 3) / Real.log 3 :=
                div_le_div₀ (by positivity) hc'_cap hlog3_pos (Real.log_le_log (by norm_num) hM3)
            _ = 1 / 2 := by field_simp [hlog3_pos.ne']
        linarith
      refine ⟨some β₁, fun β hq ↦ ?_, c_W, hcW, fun ρ hρ0 hρ1 hρz hne ↦ ?_⟩
      · cases Option.some.inj hq
        rw [hray_one] at hβ₁_z hβ₁_d
        exact ⟨hhalf, hβ₁_lt, hβ₁_z, hβ₁_d⟩
      · have hstrip := (TauCeti.LFunctions.mem_criticalStrip_iff ρ).mpr ⟨hρ0, hρ1⟩
        have hz1 : TauCeti.LFunctions.rayClassHeckeL
            (1 : TauCeti.GlobalNumberFields.RayClassCharacter 𝔪) ρ = 0 := by
          simpa [hray_one] using hρz
        have hne' :
            (some ((1 : TauCeti.GlobalNumberFields.RayClassCharacter 𝔪), β₁) : Option _) ≠
              some (1, ρ.re) ∨ ρ.im ≠ 0 :=
          hne.imp (fun h h1 ↦ h (congrArg some (Prod.mk.inj (Option.some.inj h1)).2)) id
        exact (hlog_comp |ρ.im| (abs_nonneg ρ.im)).trans (hzfr 1 ρ hstrip hz1 hne')
    · refine ⟨none, (fun _ h ↦ by cases h),
        c_W, hcW, fun ρ hρ0 hρ1 hρz _ ↦ ?_⟩
      have hstrip := (TauCeti.LFunctions.mem_criticalStrip_iff ρ).mpr ⟨hρ0, hρ1⟩
      have hz1 : TauCeti.LFunctions.rayClassHeckeL
          (1 : TauCeti.GlobalNumberFields.RayClassCharacter 𝔪) ρ = 0 := by
        simpa [hray_one] using hρz
      have hne' : (some (χ₁, β₁) : Option _) ≠ some (1, ρ.re) ∨ ρ.im ≠ 0 :=
        Or.inl fun h ↦ hχ₁ (Prod.mk.inj (Option.some.inj h)).1
      exact (hlog_comp |ρ.im| (abs_nonneg ρ.im)).trans (hzfr 1 ρ hstrip hz1 hne')

/-- Canonical exceptional real simple zero `β₁ ∈ (1 / 2, 1)` of `dedekindZetaC K` inside
Weiss's zero-free region (when present, else `none`). -/
noncomputable def excZero (K : Type*) [Field K] [NumberField K] : Option ℝ :=
  Classical.choose (exists_excZero K)

/-- Specification of `excZero K`: if `excZero K = some β₁`, then `β₁ ∈ (1 / 2, 1)` is a simple
real zero of `dedekindZetaC K`, and all other critical-strip zeros of `dedekindZetaC K` satisfy
Weiss's classical zero-free inequality. -/
theorem excZero_spec (K : Type*) [Field K] [NumberField K] :
    (∀ β₁ : ℝ, excZero K = some β₁ →
      1 / 2 < β₁ ∧ β₁ < 1 ∧
        TauCeti.LFunctions.dedekindZetaC K (β₁ : ℂ) = 0 ∧
        deriv (TauCeti.LFunctions.dedekindZetaC K) (β₁ : ℂ) ≠ 0) ∧
    ∃ c_W > (0 : ℝ), ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      TauCeti.LFunctions.dedekindZetaC K ρ = 0 →
      (excZero K ≠ some ρ.re ∨ ρ.im ≠ 0) →
      c_W / Real.log (((NumberField.discr K).natAbs : ℝ) *
        (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re :=
  Classical.choose_spec (exists_excZero K)

/-- Over `ℚ`, `dedekindZetaC ℚ` has no real zeros in `(0, 1)`, so `excZero ℚ = none`. -/
theorem excZero_rat : excZero ℚ = none := by
  by_contra hne
  obtain ⟨β₁, hβ₁⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨hhalf, hlt, hz, _⟩ := (excZero_spec ℚ).1 β₁ hβ₁
  exact TauCeti.LFunctions.dedekindZetaC_rat_ne_zero_of_Ioo (by linarith) hlt hz

/-- The real residue constant `-ζ(β) c^{-β} / β` arising from a simple real zero `β ∈ (0, 1)` of
`dedekindZetaC K`. -/
@[expose] noncomputable def constExc (c β : ℝ) : ℝ :=
  (-riemannZeta (β : ℂ) * ((c : ℂ) ^ (-(β : ℂ)) / (β : ℂ))).re

/-- Definitional unfolding of `constExc`. -/
theorem constExc_def (c β : ℝ) :
    constExc c β = (-riemannZeta (β : ℂ) * ((c : ℂ) ^ (-(β : ℂ)) / (β : ℂ))).re :=
  rfl

private lemma neg_riemannZeta_mul_cpow_div_eq {c β : ℝ} (hc : 0 < c) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    -riemannZeta (β : ℂ) * ((c : ℂ) ^ (-(β : ℂ)) / (β : ℂ)) =
      (((-(riemannZeta (β : ℂ)).re) * (c ^ (-β) / β) : ℝ) : ℂ) := by
  have hζ := PaperLib.DirichletEta.riemannZeta_ofReal_neg hβ₀ hβ₁
  have hζ_eq : riemannZeta (β : ℂ) = ((riemannZeta (β : ℂ)).re : ℂ) := Complex.ext rfl hζ.1
  have hcpow : (c : ℂ) ^ (-(β : ℂ)) = ((c ^ (-β) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_cpow hc.le]
  conv_lhs => rw [hζ_eq, hcpow]
  push_cast
  ring

/-- For `c > 0` and `β ∈ (0, 1)`, `constExc c β > 0`. -/
theorem constExc_pos {c β : ℝ} (hc : 0 < c) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    0 < constExc c β := by
  rw [constExc_def, neg_riemannZeta_mul_cpow_div_eq hc hβ₀ hβ₁, Complex.ofReal_re]
  have hζ_neg : (riemannZeta (β : ℂ)).re < 0 :=
    (PaperLib.DirichletEta.riemannZeta_ofReal_neg hβ₀ hβ₁).2
  have hfac_pos : 0 < c ^ (-β) / β := div_pos (Real.rpow_pos_of_pos hc _) hβ₀
  nlinarith

/-- Casting `constExc c β` to `ℂ` recovers `-riemannZeta (β : ℂ) * ((c : ℂ) ^ (-(β : ℂ)) / β)`. -/
theorem ofReal_constExc {c β : ℝ} (hc : 0 < c) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    (constExc c β : ℂ) = -riemannZeta (β : ℂ) * ((c : ℂ) ^ (-(β : ℂ)) / (β : ℂ)) := by
  rw [constExc_def, neg_riemannZeta_mul_cpow_div_eq hc hβ₀ hβ₁, Complex.ofReal_re]

/-- Simple-pole Laurent expansion of `dirichletSeriesDCont K S f c u * (x^u / u)` at a simple real
zero `β ∈ (0, 1)` of `dedekindZetaC K` inside the half-plane `Re(s) > max (1 - δ) 0`. -/
theorem tendsto_dirichletSeriesDCont_mul_cpow_div_sub_exc (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ β x : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ)
    (hβ_max : max (1 - δ) 0 < β) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hzeta : TauCeti.LFunctions.dedekindZetaC K (β : ℂ) = 0)
    (hderiv : deriv (TauCeti.LFunctions.dedekindZetaC K) (β : ℂ) ≠ 0)
    (hx : 0 < x) :
    ∃ L : ℂ, Tendsto
      (fun u : ℂ ↦ dirichletSeriesDCont K S f c u * ((x : ℂ) ^ u / u) -
        ((constExc c β * x ^ β : ℝ) : ℂ) / (u - (β : ℂ)))
      (𝓝[≠] (β : ℂ)) (𝓝 L) := by
  have hc : 0 < c := hf_lin.1
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hβ0' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ₀.ne'
  have hβ1' : (β : ℂ) ≠ 1 := by exact_mod_cast hβ₁.ne
  have hana_sc : AnalyticAt ℂ (dedekindZetaSC K S) (β : ℂ) :=
    analyticOnNhd_dedekindZetaSC K S (β : ℂ) hβ1'
  have hsc_zero : dedekindZetaSC K S (β : ℂ) = 0 := by rw [dedekindZetaSC_def, hzeta, zero_mul]
  let P_S : ℂ → ℂ := fun z ↦ ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))
  have hPS_diff : DifferentiableAt ℂ P_S (β : ℂ) :=
    (Differentiable.fun_finsetProd fun P _ ↦
      (differentiable_id.neg.const_cpow (Or.inl P.natCast_absNorm_ne_zero)).const_sub
        1).differentiableAt
  have hPS_ne : P_S (β : ℂ) ≠ 0 :=
    TauCeti.prod_one_sub_absNorm_cpow_neg_ne_zero S (by simpa using hβ₀)
  have hζ_diff : DifferentiableAt ℂ (TauCeti.LFunctions.dedekindZetaC K) (β : ℂ) :=
    (TauCeti.LFunctions.heckeContinuation_and_zeroExplicit_corollaries.{_, 0}.1 K
      (β : ℂ) hβ1').differentiableAt
  have hsc_deriv : deriv (dedekindZetaSC K S) (β : ℂ) ≠ 0 := by
    have heq : dedekindZetaSC K S = fun z ↦ TauCeti.LFunctions.dedekindZetaC K z * P_S z :=
      funext (dedekindZetaSC_def K S)
    rw [heq, deriv_fun_mul hζ_diff hPS_diff, hzeta, zero_mul, add_zero]
    exact mul_ne_zero hderiv hPS_ne
  let q : ℂ → ℂ := dslope (dedekindZetaSC K S) (β : ℂ)
  have hq_ana : AnalyticAt ℂ q (β : ℂ) := hana_sc.dslope (β : ℂ)
  have hq_ne : q (β : ℂ) ≠ 0 := by dsimp only [q]; rwa [dslope_same]
  have hq_ld_ana : AnalyticAt ℂ (logDeriv q) (β : ℂ) := hq_ana.deriv.div hq_ana hq_ne
  have hsc_eq : dedekindZetaSC K S = fun z ↦ (z - (β : ℂ)) * q z :=
    funext fun z ↦ (sub_smul_dslope_of_zero hsc_zero z).symm
  have hld_ev : ∀ᶠ u in 𝓝[≠] (β : ℂ),
      -logDeriv (dedekindZetaSC K S) u = -(u - (β : ℂ))⁻¹ - logDeriv q u := by
    filter_upwards [hq_ana.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      (hq_ana.continuousAt.eventually_ne hq_ne).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hune huβ
    have hmul_ld : logDeriv (dedekindZetaSC K S) u =
        logDeriv (fun z : ℂ ↦ z - (β : ℂ)) u + logDeriv q u := by
      rw [hsc_eq]
      exact logDeriv_fun_mul u (sub_ne_zero.mpr huβ) hune (differentiableAt_id.sub_const _)
        hu.differentiableAt
    rw [hmul_ld, logDeriv_apply (fun z : ℂ ↦ z - (β : ℂ)), deriv_sub_const, deriv_id'', one_div]
    ring
  let F : ℂ → ℂ := fun u ↦ riemannZeta u * (c : ℂ) ^ (-u) * ((x : ℂ) ^ u / u)
  let G : ℂ → ℂ := fun u ↦ riemannZeta u * seriesJ K (S : Set _) f c u * ((x : ℂ) ^ u / u)
  have hrz_ana : AnalyticAt ℂ riemannZeta (β : ℂ) :=
    differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton (β : ℂ) hβ1'
  have hc_ana : AnalyticAt ℂ (fun z : ℂ ↦ (c : ℂ) ^ (-z)) (β : ℂ) :=
    (differentiable_id.neg.const_cpow (Or.inl hcc)).analyticAt (β : ℂ)
  have hx_ana : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z / z) (β : ℂ) :=
    ((differentiable_id.const_cpow (Or.inl hx0)).analyticAt (β : ℂ)).div analyticAt_id hβ0'
  have hJ_ana : AnalyticAt ℂ (seriesJ K (S : Set _) f c) (β : ℂ) :=
    (differentiableOn_seriesJ K (S : Set _) f hf_pos hf_lin).analyticAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hβ_max))
  have hF_ana : AnalyticAt ℂ F (β : ℂ) := (hrz_ana.mul hc_ana).mul hx_ana
  have hG_ana : AnalyticAt ℂ G (β : ℂ) := (hrz_ana.mul hJ_ana).mul hx_ana
  have hF_val : F (β : ℂ) = -((constExc c β * x ^ β : ℝ) : ℂ) := by
    dsimp only [F]
    rw [Complex.ofReal_mul, ofReal_constExc hc hβ₀ hβ₁, Complex.ofReal_cpow hx.le]
    ring
  refine ⟨G (β : ℂ) - F (β : ℂ) * logDeriv q (β : ℂ) - deriv F (β : ℂ), ?_⟩
  refine (((hG_ana.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub
    (((hF_ana.mul hq_ld_ana).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)).sub
    (hasDerivAt_iff_tendsto_slope.mp hF_ana.differentiableAt.hasDerivAt)).congr' ?_
  filter_upwards [hld_ev, self_mem_nhdsWithin] with u hu_ld _
  rw [dirichletSeriesDCont_def, hu_ld]
  change G u - (F * logDeriv q) u - slope F (β : ℂ) u = _
  rw [slope_def_field, hF_val]
  dsimp only [F, G, Pi.mul_apply]
  ring

end Papers.arxiv_2603_13720

end
